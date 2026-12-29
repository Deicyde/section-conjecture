#!/usr/bin/env python3
"""Independently audit the suffix of the pinned Lean 4.34.1 comparison export.

python3 validate_tail.py boundary.json delta.ndjson tail.ndjson

Requires uncompressed files. Trusts the base name/arity table and counts in
boundary.json from the authenticated scan. Does not read the base, infer proof
types, or replace kernel replay. No imports from the linker or exporter.
"""
import argparse
from array import array
import hashlib
import json
import sys

MIT = "c3072ccce91fe4e6e9cd4019a5508ec39d721cca6058f24f0f20f2fb586dc5c7"
DELTA = "cd384a8cdb609a466ed52eb5f803cf646b2894baeb57112eab4c7a6be697e680"
F = "SectionsAndComplements.FunctionField₂."
R = F + "RiemannRochCurve."
P = "MainClauses.AnabelianReciprocity.PadicSection."
L = "MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw."
G = "GlnComparison."
DOMAINS = [F + "FieldForm", P + "GoodReductionForm"]
ROOTS = [G + "portable_global", G + "portable_local"]
TARGETS = [G + x for x in ("globalFixedPlace", "sectionConjectureFor", "goodReduction")]
AXIOMS = ["Classical.choice", "Quot.sound", "propext"]
# Order of extra paths in the boundary index, after delta's own name table.
PREMISES = [R + "lib", R + "rr", R + "canon", L + "section_riemannExistence",
            L + "section_hom", P + "goodReductionForm", L + "localToGlobal",
            F + "completion_decomposition_inertia", F + "pAe_of_goodReductionForm",
            F + "lawAe_of_localToGlobal", F + "fieldForm_of_ae"]
EXTRA = AXIOMS + DOMAINS + PREMISES + [ROOTS[0], G + "direct_of_fieldForm",
                                      ROOTS[1], G + "direct_of_goodReductionForm"] + TARGETS

# Application trees, with string leaves for monomorphic constants. Compare with
# AnabelianGeometry/SectionConjecture/OpenCurves/Main.lean, lines 7–12.
RR = (R + "rr", R + "lib")
LOCAL = P + "goodReductionForm"
PROOFS = [
    (F + "fieldForm_of_ae", RR, (R + "canon", R + "lib"),
     L + "section_riemannExistence", L + "section_hom",
     (F + "pAe_of_goodReductionForm", RR, LOCAL),
     (F + "lawAe_of_localToGlobal", L + "localToGlobal", F + "completion_decomposition_inertia")),
    (ROOTS[0], TARGETS[0]),
    (ROOTS[1], LOCAL),
]


def check(test, why):
    if not test:
        raise ValueError(why)


def nat(n):
    check(type(n) is int and n >= 0, f"expected natural number, got {n!r}")
    return n


def unique(items):
    obj = dict(items)
    check(len(items) == len(obj), "duplicate JSON key")
    return obj


def parse(line):
    def invalid(x):
        raise ValueError(f"invalid JSON number {x}")
    row = json.loads(line.decode("utf8"), object_pairs_hook=unique,
                     parse_float=invalid, parse_constant=invalid)
    check(type(row) is dict, "expected a JSON object")
    return row


def path(row, by_id):
    if "str" in row:
        part = row["str"]["str"]
        check(type(part) is str, "nonstring name")
        return by_id[nat(row["str"]["pre"])] + (part,)
    return by_id[nat(row["num"]["pre"])] + (nat(row["num"]["i"]),)


def members(row):
    if "inductive" in row:
        for group in ("types", "ctors", "recs"):
            for member in row["inductive"][group]:
                yield group, member
    else:
        check(len(row) == 1, "bad declaration")
        yield next(iter(row.items()))


def inventory(src):
    """Index just the original name/declaration rows on a first pass."""
    sha = hashlib.sha256()
    paths, decl = [()], {}
    for line in src:
        sha.update(line)
        if line.startswith(b'{"in":'):
            row = json.loads(line)
            check(row["in"] == len(paths), "nondense source names")
            paths.append(path(row, paths))
        elif b'"levelParams":' in line:
            for kind, d in members(json.loads(line)):
                check(kind in ("types", "ctors", "recs", "thm", "def", "opaque"),
                      "unexpected declaration or added axiom")
                check(d["name"] not in decl, "duplicate delta declaration")
                decl[d["name"]] = (kind, len(d["levelParams"]), d["type"])
    check(sha.hexdigest() == DELTA, "unexpected delta digest")
    src.seek(0)
    return paths, decl


class Boundary:
    def __init__(self, data, paths, delta):
        check(data["base_hash"] == MIT, "wrong base digest recorded")
        self.offset = nat(data["counts"]["ie"])
        self.levels = nat(data["counts"]["il"])
        self.names = nat(data["counts"]["in"])
        self.ids = {p: i for i, p in enumerate(paths)}
        check(len(self.ids) == len(paths), "duplicate source name")
        for name in EXTRA:
            p = ()
            for part in name.split("."):
                p += (part,)
                if p not in self.ids:
                    self.ids[p] = len(paths)
                    paths.append(p)
        ids = data["names"]
        check(len(ids) == len(paths) and ids[0] == 0, "name boundary size mismatch")
        self.by_id = {}
        for i, k in enumerate(ids):
            if k is not None:
                check(nat(k) <= self.names and k not in self.by_id, "bad base name index")
                self.by_id[k] = paths[i]
                check(not i or ids[self.ids[paths[i][:-1]]] is not None, "missing base prefix")
        self.fresh = len(paths) - len(self.by_id)
        self.base = {}
        for key, (kind, arity) in data["decls"].items():
            i = nat(int(key))
            check(i and ids[i] is not None and i not in self.base, "bad base declaration id")
            if kind == "axiom":
                check(paths[i] in [tuple(x.split(".")) for x in AXIOMS], "nonstandard axiom")
            if i in delta:
                check(paths[i][0] not in ("SectionConjecture", "AnabProof", "GlnComparison")
                      and (kind, arity) == delta[i][:2], "unsafe name overlap")
            self.base[i] = (kind, nat(arity))
        for domain in DOMAINS:
            check(self.base[self.id(domain)] == ("def", 0), domain)
        for thm in PREMISES:
            check(self.base[self.id(thm)] == ("thm", 0), thm)
        for root in ROOTS:
            check(delta[self.id(root)][:2] == ("thm", 0), root)
        for name in TARGETS:
            check(self.id(name) not in self.base and self.id(name) not in delta, name)

    def id(self, text):
        return self.ids[tuple(text.split("."))]

    def finish_names(self, rows):
        indices = {p: i for i, p in self.by_id.items()}
        for k in range(self.names + 1, self.names + self.fresh + 1):
            row = next(rows)
            p = path(row, self.by_id)
            part, parent = p[-1], indices[p[:-1]]
            if type(part) is str:
                expected = {"in": k, "str": {"pre": parent, "str": part}}
            else:
                expected = {"in": k, "num": {"pre": parent, "i": part}}
            check(nat(row["in"]) == k and row == expected and p in self.ids
                  and p not in indices, "invalid fresh name row")
            self.by_id[k] = p
            indices[p] = k

        self.indices = indices
        check(indices.keys() == self.ids.keys(), "name table coverage")
        self.inverse = {i: self.ids[p] for i, p in self.by_id.items()}


class Audit:
    def __init__(self, boundary, decl):
        self.b = boundary
        self.expr, self.level, self.added, self.shared = 0, 0, 0, 0
        # One plus the largest loose de Bruijn index, or zero for a closed
        # expression. Removing a forall is valid here only for a closed body.
        self.depth = array("I")
        self.decl = decl
        self.types = {decl[boundary.id(root)][2]: boundary.id(domain)
                      for root, domain in zip(ROOTS, DOMAINS)}
        self.domains = {}
        self.stripped = {}
        self.used = set()

    def undo(self, row, expected):
        """Resolve linked references back into the source's three index spaces."""
        def n(i):
            return self.b.inverse[nat(i)]

        def e(i):
            k = nat(i) - self.b.offset
            check(0 <= k < self.expr, "expression references base or later row")
            return k

        def l(i):
            if nat(i) == 0:
                return 0
            k = i - self.b.levels
            check(1 <= k <= self.level, "level references base or later row")
            return k

        if "il" in expected:
            check(nat(row["il"]) == self.level + 1 + self.b.levels, "bad level index")
            row["il"] = self.level + 1
            if "succ" in row:
                row["succ"] = l(row["succ"])
            elif "param" in row:
                row["param"] = n(row["param"])
            else:
                tag = "max" if "max" in row else "imax"
                row[tag] = list(map(l, row[tag]))
            self.level += 1
        elif "ie" in expected:
            check(nat(row["ie"]) == self.expr + self.b.offset, "bad expression index")
            row["ie"] = self.expr
            tag, = row.keys() - {"ie"}
            r, depth = row[tag], 0
            if tag == "app":
                r["fn"], r["arg"] = e(r["fn"]), e(r["arg"])
                depth = max(self.depth[r["fn"]], self.depth[r["arg"]])
            elif tag == "const":
                k = r["name"] = n(r["name"])
                r["us"] = list(map(l, r["us"]))
                arity = (self.decl[k] if k in self.decl else self.b.base[k])[1]
                check(arity == len(r["us"]), "wrong number of constant levels")
                if k in self.types.values():
                    self.domains[self.expr] = k
                self.used.add(k)
            elif tag == "sort":
                row[tag] = l(r)
            elif tag == "bvar":
                depth = nat(r) + 1
            elif tag in ("lam", "letE", "forallE"):
                r["name"], r["type"], r["body"] = n(r["name"]), e(r["type"]), e(r["body"])
                depth = max(self.depth[r["type"]], self.depth[r["body"]] - 1)
                if tag == "letE":
                    r["value"] = e(r["value"])
                    depth = max(depth, self.depth[r["value"]])
                if self.expr in self.types:
                    k = self.types[self.expr]
                    check(tag == "forallE" and self.domains[r["type"]] == k
                          and self.depth[r["body"]] == 0, "wrong or dependent root premise")
                    self.stripped[k] = (r["type"], r["body"])
            elif tag == "proj":
                r["typeName"], r["struct"] = n(r["typeName"]), e(r["struct"])
                depth = self.depth[r["struct"]]
                self.used.add(r["typeName"])
            elif tag not in ("natVal", "strVal"):
                raise ValueError(f"unexpected expression {tag}")
            self.depth.append(depth)
            self.expr += 1
        else:
            for kind, d in members(row):
                check(kind in ("types", "ctors", "recs", "thm", "def", "opaque"),
                      "unexpected declaration or added axiom")
                for key in ("name", "induct"):
                    if key in d:
                        d[key] = n(d[key])
                for key in ("all", "levelParams", "ctors"):
                    if key in d:
                        d[key] = list(map(n, d[key]))
                for key in ("type", "value"):
                    if key in d:
                        d[key] = e(d[key])
                        check(self.depth[d[key]] == 0, "open declaration")
                for rule in d.get("rules", []):
                    rule["rhs"], rule["ctor"] = e(rule["rhs"]), n(rule["ctor"])
                self.added += 1

    def verify(self, src, rows):
        self.b.finish_names(rows)
        sha = hashlib.sha256()
        for line_no, line in enumerate(src, 1):
            sha.update(line)
            if line_no == 1 or line.startswith(b'{"in":'):
                continue
            orig = json.loads(line)
            if "ie" not in orig and "il" not in orig:
                shared = [d["name"] in self.b.base for _, d in members(orig)]
                if any(shared):
                    check(all(shared), "partial inductive overlap")
                    self.shared += len(shared)
                    continue
            row = next(rows)
            self.undo(row, orig)
            # Python's ordinary equality conflates True with 1 and False
            # with 0. Compare the JSON too, including all non-reference fields.
            check(orig == row and json.dumps(orig, sort_keys=True) == json.dumps(row, sort_keys=True),
                  f"mismatched delta line {line_no}")
        check(sha.hexdigest() == DELTA, "delta modified during comparison")
        check(self.added + self.shared == len(self.decl), "declaration coverage")
        check(self.used <= self.decl.keys() | self.b.base.keys(), "unresolved reference")
        print(f"Matched {self.expr} expressions, {self.level} levels, {self.added} declarations, "
              f"{self.shared} reused, {len(self.used - self.decl.keys())} external constant/projection references")
        self.specializations(rows)

    def specializations(self, rows):
        global_pair, local_pair = [self.stripped[self.b.id(x)] for x in DOMAINS]
        types = (*global_pair, local_pair[1])
        terms, used = {}, set()
        index = self.expr + self.b.offset
        for name, typ, tree in zip(TARGETS, types, PROOFS):
            row = next(rows)
            while "ie" in row:
                check(nat(row.pop("ie")) == index and len(terms) < 64, "unexpected proof index")
                if set(row) == {"const"}:
                    c = row["const"]
                    check(set(c) == {"us", "name"} and c["us"] == [], "bad proof constant")
                    p = self.b.by_id[nat(c["name"])]
                    check(all(type(x) is str and "." not in x for x in p), "bad path component")
                    terms[index] = ".".join(p)
                else:
                    check(set(row) == {"app"} and set(row["app"]) == {"fn", "arg"}, "bad app")
                    fn, arg = nat(row["app"]["fn"]), nat(row["app"]["arg"])
                    head = terms[fn]
                    terms[index] = (*(head if type(head) is tuple else (head,)), terms[arg])
                    used.update((fn, arg))
                index += 1
                row = next(rows)
            k = self.b.indices[tuple(name.split("."))]
            proof = nat(row["thm"]["value"])
            check(row == {"thm": {"name": k, "levelParams": [], "type": typ + self.b.offset,
                                  "value": proof, "all": [k]}}, "wrong theorem or conclusion")
            check(terms[proof] == tree, f"wrong proof application tree for {name}")
            used.add(proof)
            print(f"Matched {name}, linked type {typ + self.b.offset}, proof {proof}")
        check(next(rows, None) is None and used == terms.keys(), "extraneous records")
        print("Suffix matches the indexed fragment and three specializations. No kernel replay.")


def main():
    cli = argparse.ArgumentParser(description=__doc__,
                                  formatter_class=argparse.RawDescriptionHelpFormatter)
    for label in ("boundary", "delta", "tail"):
        cli.add_argument(label)
    a = cli.parse_args()
    with open(a.boundary, "rb") as base, open(a.delta, "rb") as src, open(a.tail, "rb") as tail:
        paths, decl = inventory(src)
        b = Boundary(parse(base.read()), paths, decl)
        Audit(b, decl).verify(src, map(parse, tail))


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, IndexError, KeyError, TypeError, StopIteration) as err:
        sys.exit(f"audit failed ({type(err).__name__}): {err}")
