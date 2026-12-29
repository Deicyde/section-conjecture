#!/usr/bin/env python3
"""Join two Lean 4 NDJSON 3.1.0 exports and specialize the section comparison.

    python3 merge.py --mit Results-solution.ndjson PackedCheck.ndjson joined.ndjson
    zstd -dc Results-solution.ndjson.zst | python3 merge.py --mit - PackedCheck.ndjson -

Use uncompressed input. The base can be a pipe. The adapter must be seekable.
The standard v4.34.0 lean4export emits dense, increasing indices independently
for names, levels and expressions. We keep the whole base, reuse declarations
by structural Lean name and never retain its expression graph. We copy the
adapter's expression graph at fresh indices, even for shared declarations.
The intended reader is stock Lean 4.36 leanchecker, which permits distinct
indices for structurally equal expressions. The merger is NOT a verifier.
Require successful process exits, kernel replay and an independent statement
comparison before relying on the output. Do not use a partial pipe result.

See https://github.com/leanprover/lean4export/blob/v4.34.0/Export.lean
and https://math.mit.edu/~drew/gln/ for the base's uncompressed SHA-256.
"""

import argparse
import hashlib
import json
import sys
from contextlib import ExitStack, contextmanager
from pathlib import Path

MIT_SHA256 = "c3072ccce91fe4e6e9cd4019a5508ec39d721cca6058f24f0f20f2fb586dc5c7"
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
PROTECTED = {"SectionConjecture", "AnabProof", "GlnComparison"}
F = "SectionsAndComplements.FunctionField₂."
RR = F + "RiemannRochCurve."
AR = "MainClauses.AnabelianReciprocity."
LAW = AR + "AnabelianReciprocityLaw."
PAD = AR + "PadicSection."
G = "GlnComparison."
FIELD, GOOD = F + "FieldForm", PAD + "GoodReductionForm"
INPUTS = (RR + "lib", RR + "rr", RR + "canon", LAW + "section_riemannExistence",
          LAW + "section_hom", PAD + "goodReductionForm", LAW + "localToGlobal",
          F + "completion_decomposition_inertia", F + "pAe_of_goodReductionForm",
          F + "lawAe_of_localToGlobal", F + "fieldForm_of_ae")
ROOTS = ((G + "portable_global", G + "direct_of_fieldForm"),
         (G + "portable_local", G + "direct_of_goodReductionForm"))
OUTPUTS = (G + "globalFixedPlace", G + "sectionConjectureFor", G + "goodReduction")


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def nat(n):
    if type(n) is not int or n < 0:
        raise ValueError(f"bad natural number {n!r}")
    return n


def record(pairs):
    obj = dict(pairs)
    require(len(obj) == len(pairs), "duplicate JSON key")
    return obj


def parse(raw):
    obj = json.loads(raw.decode("utf-8"), object_pairs_hook=record)
    require(type(obj) is dict, "expected an object")
    return obj


def header(line):
    obj = parse(line)
    require(obj.keys() == {"meta"}, "expected export metadata")
    meta = obj["meta"]
    require(meta["format"]["version"] == "3.1.0", "expected export format 3.1.0")
    lean = meta["lean"]
    require(lean["version"] and lean["githash"], "missing Lean version or revision")
    return lean


def emit(out, obj):
    out.write(json.dumps(obj, ensure_ascii=False, separators=(",", ":"),
                         allow_nan=False).encode("utf-8") + b"\n")


def nodes(row):
    """Yield (kind, declaration) for every member of an indivisible record."""
    require(len(row) == 1, "unexpected declaration record")
    kind, d = next(iter(row.items()))
    if kind == "inductive":
        require(d.keys() == {"types", "ctors", "recs"} and d["types"], "bad inductive block")
        for group in ("types", "ctors", "recs"):
            for v in d[group]:
                yield group, v
    else:
        require(kind in ("axiom", "def", "thm", "opaque", "quot"), f"unknown record {kind}")
        yield kind, d


def component(row):
    require(len(row) == 2, "bad name record")
    if "str" in row:
        data = row["str"]
        atom = data["str"]
        require(type(atom) is str, "bad string component")
    else:
        data = row["num"]
        atom = nat(data["i"])
    return nat(data["pre"]), atom


class Names:
    """Trie indexed by adapter name ids, extended with the synthesis names.

    String components containing dots and numeric components are distinct.
    A base prefix outside the trie can never have a descendant inside it.
    """

    def __init__(self):
        self.edges = {}
        self.parts = [(0, None)]
        self.protected = [False]
        self.target = [0]  # local id -> output id
        self.matched = {0: 0}  # base id -> local id, only for names of interest

    def intern(self, parent, atom):
        key = (parent, atom)
        if key not in self.edges:
            require(parent < len(self.parts), "missing name prefix")
            self.edges[key] = len(self.parts)
            self.parts.append(key)
            self.protected.append(self.protected[parent] or (parent == 0 and atom in PROTECTED))
            self.target.append(None)
        return self.edges[key]

    def symbol(self, text):
        k = 0
        for part in text.split("."):
            k = self.intern(k, part)
        return k

    def display(self, k):
        path = []
        while k:
            k, atom = self.parts[k]
            path.append(str(atom))
        return ".".join(reversed(path))

    def match(self, row):
        pre, atom = component(row)
        k = self.edges.get((self.matched.get(pre), atom))
        if k is not None:
            require(self.target[k] is None, "duplicate base name node")
            self.target[k] = row["in"]
            self.matched[row["in"]] = k

    def allocate(self, out, last):
        for k, (parent, atom) in enumerate(self.parts):
            if self.target[k] is None:
                last += 1
                self.target[k] = last
                if type(atom) is str:
                    row = {"str": {"pre": self.target[parent], "str": atom}}
                else:
                    row = {"num": {"pre": self.target[parent], "i": atom}}
                emit(out, {"in": last, **row})


def policy(kind, decl, k, standard):
    if kind == "axiom":
        require(k in standard, f"nonstandard axiom at name index {decl['name']}")
    require(decl.get("isUnsafe", False) is False and decl.get("safety", "safe") == "safe",
            "unsafe or partial declaration")


def inventory(adapter, names):
    """Index the small side first. Its second pass parses every record."""
    digest = hashlib.sha256()
    first = adapter.readline()
    lean = header(first)
    digest.update(first)
    decls = {}
    for raw in adapter:
        digest.update(raw)
        # Both keys are written literally by lean4export. Reject any omitted
        # names or declarations in the full second pass before publication.
        if b'"in"' not in raw and b'"levelParams"' not in raw:
            continue
        row = parse(raw)
        if "in" in row:
            idx = nat(row["in"])
            require(idx == len(names.parts) and names.intern(*component(row)) == idx,
                    "expected fresh, dense adapter names")
        elif "ie" not in row and "il" not in row:
            for kind, d in nodes(row):
                k = nat(d["name"])
                require(0 < k < len(names.parts) and k not in decls,
                        f"missing or duplicate adapter declaration name {k}")
                decls[k] = (kind, len(d["levelParams"]), nat(d["type"]))
    adapter.seek(0)
    return lean, digest.digest(), decls


def blocks(stream):
    """Read whole lines in batches, including unusually long declarations."""
    while True:
        part = stream.read(4 << 20)
        if not part:
            break
        if not part.endswith(b"\n"):
            part += stream.readline()
        yield part


def containing(block, marker):
    start = 0
    while True:
        i = block.find(marker, start)
        if i < 0:
            break
        begin = block.rfind(b"\n", start, i) + 1
        if begin == 0:
            begin = start
        end = block.find(b"\n", i)
        if end < 0:
            end = len(block)
        yield parse(block[begin:end])
        start = end + 1


class Base:
    def __init__(self, names, standard):
        self.names = names
        self.standard = standard
        self.counts = {"in": 0, "il": 0, "ie": 0}
        self.decls = {}

    def declaration(self, row):
        for kind, d in nodes(row):
            n = nat(d["name"])
            require(0 < n <= self.counts["in"], f"invalid base declaration index {n}")
            k = self.names.matched.get(n)
            policy(kind, d, k, self.standard)
            if k is not None:
                require(k not in self.decls, f"duplicate base declaration at index {n}")
                self.decls[k] = (kind, len(d["levelParams"]))

    def scan(self, stream, out, lean, mit, tail):
        first = stream.readline()
        require(header(first) == lean, "Lean version or revision mismatch")
        h = hashlib.sha256(first)
        if not tail:
            out.write(first)
        newline = first.endswith(b"\n")
        for block in blocks(stream):
            h.update(block)
            if not tail:
                out.write(block)
            newline = block.endswith(b"\n")
            if mit:
                # The official exporter uses compact JSON, literal keys,
                # dense ids and no metadata annotations. Index just the
                # name and declaration lines. This fast path is valid ONLY
                # for the exact bytes authenticated at the end of the pass.
                for row in containing(block, b'"in":'):
                    self.counts["in"] += 1
                    require(row["in"] == self.counts["in"], "unexpected MIT name order")
                    self.names.match(row)
                for row in containing(block, b'"levelParams":'):
                    self.declaration(row)
                self.counts["ie"] += block.count(b'"ie":')
                self.counts["il"] += block.count(b'"il":')
            else:
                for raw in block.split(b"\n"):
                    if not raw:
                        continue
                    row = parse(raw)
                    for key in self.counts:
                        if key in row:
                            require(nat(row[key]) == self.counts[key] + (key != "ie"),
                                    f"expected dense base {key} indices")
                            self.counts[key] += 1
                            if key == "in":
                                self.names.match(row)
                            break
                    else:
                        self.declaration(row)
        if not newline:
            out.write(b"\n")
        if mit:
            require(h.hexdigest() == MIT_SHA256, "MIT uncompressed SHA-256 mismatch")
        print(f"Base SHA-256 {h.hexdigest()}, node counts {self.counts}", file=sys.stderr)


class Adapter:
    def __init__(self, base, decls, max_name, merge_only):
        self.base = base
        self.names = base.names
        self.decls = decls
        # A boundary-only export can omit an existing declaration and its
        # dependencies. Check each reference against the real base, never
        # just a third-party list of candidate shared names.
        self.available = set(base.decls).union(decls)
        self.last_name = max_name
        self.expr = 0
        self.level = 0
        self.seen_name = 0
        self.offset = base.counts["ie"]
        self.level_offset = base.counts["il"]
        self.roots = []
        self.domains = {}
        self.types = {}
        self.retained = self.reused = 0
        for k, (kind, arity, _) in decls.items():
            shared = base.decls.get(k)
            if shared is None:
                continue
            if self.names.protected[k]:
                raise ValueError(f"reserved name collision: {self.names.display(k)}")
            if shared != (kind, arity):
                raise ValueError(f"shared declaration kind or arity mismatch: {self.names.display(k)}")
        if not merge_only:
            sym = self.names.symbol
            for text in (FIELD, GOOD, *INPUTS):
                expect = "def" if text in (FIELD, GOOD) else "thm"
                require(base.decls.get(sym(text)) == (expect, 0),
                        f"missing or polymorphic base {expect}: {text}")
            for text in OUTPUTS:
                require(sym(text) not in decls and sym(text) not in base.decls,
                        f"result already declared: {text}")
            for candidates in ROOTS:
                root = next((x for x in candidates if sym(x) in decls), None)
                require(root, f"expected one of {candidates}")
                k = sym(root)
                require(decls[k][:2] == ("thm", 0), f"expected monomorphic theorem {root}")
                self.roots.append((root, decls[k][2]))
            print("Selected implications", *(r for r, _ in self.roots), file=sys.stderr)
        self.watch = {idx for _, idx in self.roots}
        self.expected = ({self.names.target[self.names.symbol(x)] for x in (FIELD, GOOD)}
                         if self.roots else set())

    def n(self, idx):
        if nat(idx) > self.seen_name:
            raise ValueError(f"unbound adapter name {idx}")
        return self.names.target[idx]

    def reference(self, idx):
        target = self.n(idx)
        if idx not in self.available:
            raise ValueError(f"missing declaration: {self.names.display(idx)}")
        return target

    def l(self, idx):
        if nat(idx) > self.level:
            raise ValueError(f"unbound adapter level {idx}")
        return self.level_offset + idx if idx else 0

    def e(self, idx):
        if nat(idx) >= self.expr:
            raise ValueError(f"unbound adapter expression {idx}")
        return self.offset + idx

    def rewrite_level(self, tag, data):
        if tag == "succ":
            return self.l(data)
        if tag in ("max", "imax"):
            require(len(data) == 2, "invalid binary level")
            return [self.l(x) for x in data]
        if tag == "param":
            return self.n(data)
        raise ValueError(f"unknown level tag {tag}")

    def rewrite_expr(self, tag, data):
        # Every primitive has its own index space. In particular bvar and
        # projection indices are literal numbers, not expression references.
        if tag == "sort":
            return self.l(data)
        if tag == "const":
            data["name"] = self.reference(data["name"])
            data["us"] = [self.l(j) for j in data["us"]]
            if data["name"] in self.expected and not data["us"]:
                self.domains[self.expr + self.offset] = data["name"]
        elif tag == "app":
            data["fn"], data["arg"] = self.e(data["fn"]), self.e(data["arg"])
        elif tag in ("lam", "forallE", "letE"):
            data["name"] = self.n(data["name"])
            data["type"], data["body"] = self.e(data["type"]), self.e(data["body"])
            if tag == "letE":
                data["value"] = self.e(data["value"])
            if tag == "forallE" and self.expr in self.watch:
                self.types[self.expr] = (data["type"], data["body"])
        elif tag == "proj":
            data["typeName"] = self.reference(data["typeName"])
            data["struct"] = self.e(data["struct"])
        elif tag == "mdata":
            data["expr"] = self.e(data["expr"])
        elif tag not in ("bvar", "natVal", "strVal"):
            raise ValueError(f"unknown expression tag {tag}")
        return data

    def rewrite_decl(self, row):
        members = list(nodes(row))
        shared = []
        for kind, d in members:
            k = nat(d["name"])
            policy(kind, d, k, self.base.standard)
            require(self.decls.pop(k, None) == (kind, len(d["levelParams"]), d["type"]),
                    f"changed declaration at index {k}")
            shared.append(k in self.base.decls)
        if any(shared):
            require(all(shared), "partial overlap of a mutual inductive block")
            self.reused += len(members)
            return False
        for kind, d in members:
            d["name"] = self.n(d["name"])
            d["type"] = self.e(d["type"])
            if kind in ("def", "opaque", "thm"):
                d["value"] = self.e(d["value"])
            for label in ("levelParams", "all", "ctors"):
                if label in d:
                    d[label] = [self.n(x) for x in d[label]]
            if kind == "ctors":
                d["induct"] = self.n(d["induct"])
            if kind == "recs":
                for rule in d["rules"]:
                    rule["ctor"] = self.n(rule["ctor"])
                    rule["rhs"] = self.e(rule["rhs"])
        self.retained += len(members)
        return True

    def append(self, stream, out, digest):
        h = hashlib.sha256(stream.readline())
        for raw in stream:
            h.update(raw)
            row = parse(raw)
            if "in" in row:
                self.seen_name += 1
                require(self.seen_name <= self.last_name and row["in"] == self.seen_name
                        and component(row) == self.names.parts[self.seen_name],
                        "adapter name table changed")
                continue
            if "ie" in row:
                require(nat(row.pop("ie")) == self.expr and len(row) == 1,
                        "expected dense adapter expressions")
                tag, data = next(iter(row.items()))
                row = {"ie": self.expr + self.offset, tag: self.rewrite_expr(tag, data)}
                self.expr += 1
            elif "il" in row:
                require(nat(row.pop("il")) == self.level + 1 and len(row) == 1,
                        "expected dense adapter levels")
                tag, data = next(iter(row.items()))
                row = {"il": self.level + 1 + self.level_offset, tag: self.rewrite_level(tag, data)}
                self.level += 1
            elif not self.rewrite_decl(row):
                continue
            emit(out, row)
        require(h.digest() == digest and self.seen_name == self.last_name and not self.decls,
                "adapter changed during merge")
        print(f"Adapter SHA-256 {h.hexdigest()}, added {self.retained} declarations, "
              f"reused {self.reused}", file=sys.stderr)

    def specialize(self, out):
        if not self.roots:
            return
        def name(text):
            return self.names.target[self.names.symbol(text)]

        def expression(tag, data):
            idx = self.offset + self.expr
            self.expr += 1
            emit(out, {"ie": idx, tag: data})
            return idx

        def apply(text, *args):
            result = expression("const", {"name": name(text), "us": []})
            for arg in args:
                result = expression("app", {"fn": result, "arg": arg})
            return result

        def prove(text, typ, value):
            k = name(text)
            emit(out, {"thm": {"name": k, "levelParams": [], "type": typ,
                               "value": value, "all": [k]}})
            print(f"Appended {text} at name index {k}", file=sys.stderr)

        # Both implications are nondependent in their first proof argument.
        # Their remaining binders are already present in the body, so no
        # substitution or reordering of fields and instances is needed.
        for (root, idx), domain in zip(self.roots, (FIELD, GOOD)):
            require(idx in self.types and self.domains.get(self.types[idx][0]) == name(domain),
                    f"unexpected first binder of {root}")
        (global_fn, x), (local_fn, y) = self.roots
        field, target = self.types[x]
        _, restricted = self.types[y]

        # Closed expression in OpenCurves/Main.lean, lines 7–12. All constants
        # are monomorphic. The arguments below include every premise of each
        # helper, with no field or universe arguments left implicit.
        lib = apply(RR + "lib")
        rr = apply(RR + "rr", lib)
        canon = apply(RR + "canon", lib)
        local = apply(PAD + "goodReductionForm")
        ae = apply(F + "pAe_of_goodReductionForm", rr, local)
        law = apply(F + "lawAe_of_localToGlobal", apply(LAW + "localToGlobal"),
                    apply(F + "completion_decomposition_inertia"))
        fixed = apply(F + "fieldForm_of_ae", rr, canon, apply(LAW + "section_riemannExistence"),
                      apply(LAW + "section_hom"), ae, law)
        prove(OUTPUTS[0], field, fixed)
        prove(OUTPUTS[1], target, apply(global_fn, apply(OUTPUTS[0])))
        prove(OUTPUTS[2], restricted, apply(local_fn, local))


def merge(base_stream, adapter, out, *, mit=False, merge_only=False, tail=False, boundary=None):
    names = Names()
    lean, digest, decls = inventory(adapter, names)
    max_name = len(names.parts) - 1
    standard = {names.symbol(t) for t in sorted(STANDARD)}
    if not merge_only:
        for t in (FIELD, GOOD, *INPUTS, *ROOTS[0], *ROOTS[1], *OUTPUTS):
            names.symbol(t)
    base = Base(names, standard)
    base.scan(base_stream, out, lean, mit, tail)
    if boundary is not None:
        require(mit, "boundary recording requires the pinned base")
        json.dump(dict(names=names.target, decls=base.decls, counts=base.counts,
                       base_hash=MIT_SHA256), boundary)
    names.allocate(out, base.counts["in"])
    extra = Adapter(base, decls, max_name, merge_only)
    extra.append(adapter, out, digest)
    extra.specialize(out)
    out.flush()


@contextmanager
def destination(filename):
    if filename == "-":
        yield sys.stdout.buffer
        return
    path = Path(filename)
    stream = path.open("xb", buffering=1 << 20)
    try:
        with stream:
            yield stream
    except BaseException:
        path.unlink(missing_ok=True)
        raise


def main():
    cli = argparse.ArgumentParser(description=__doc__,
                                  formatter_class=argparse.RawDescriptionHelpFormatter)
    cli.add_argument("base", help="uncompressed solution export, or - for stdin")
    cli.add_argument("adapter", type=Path, help="uncompressed comparison export")
    cli.add_argument("output", help="new output path, or - for stdout")
    cli.add_argument("--mit", action="store_true",
                     help="accelerate the base scan and require the MIT uncompressed digest")
    cli.add_argument("--merge-only", action="store_true",
                     help="merge declarations without specializing the comparison (tests)")
    cli.add_argument("--append-only", action="store_true",
                     help="write just the suffix to concatenate after the unchanged base")
    args = cli.parse_args()
    with ExitStack() as stack:
        source = sys.stdin.buffer if args.base == "-" else stack.enter_context(
            open(args.base, "rb", buffering=1 << 20))
        adapter = stack.enter_context(args.adapter.open("rb", buffering=1 << 20))
        out = stack.enter_context(destination(args.output))
        merge(source, adapter, out, mit=args.mit, merge_only=args.merge_only,
              tail=args.append_only)


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, TypeError, KeyError, IndexError) as exc:
        sys.exit(f"merge failed: {exc}")
