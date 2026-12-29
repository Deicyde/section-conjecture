"""Kernel smoke test for the linker using unrelated propositions over natural numbers."""
import io
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

import merge


def main(exporter, checker):
    exporter = Path(exporter).resolve()
    checker = Path(checker).resolve()
    # Redirect every logical name into an isolated, tiny example.
    prefix = "Smoke."
    for field in ("F", "RR", "AR", "LAW", "PAD", "G", "FIELD", "GOOD"):
        setattr(merge, field, prefix + getattr(merge, field))
    merge.INPUTS = tuple(prefix + name for name in merge.INPUTS)
    merge.OUTPUTS = tuple(prefix + name for name in merge.OUTPUTS)
    merge.ROOTS = tuple(tuple(prefix + n for n in names) for names in merge.ROOTS)
    merge.PROTECTED = {"TestReserved"}
    lib, rr, canon, first, second, good, law, inertia, local_ae, global_ae, combine = merge.INPUTS
    wrap, aux = [names[0] for names in merge.ROOTS]
    base = f"""import Init
def {merge.FIELD} : Prop := ∀ x : Nat, x = x
def {merge.GOOD} : Prop := True
theorem {lib} : True := True.intro
theorem {rr} (x : True) : True := x
theorem {canon} (x : True) : True := x
theorem {first} : True := True.intro
theorem {second} : True := True.intro
theorem {good} : {merge.GOOD} := True.intro
theorem {law} : True := True.intro
theorem {inertia} : True := True.intro
theorem {local_ae} (_ : True) (x : {merge.GOOD}) : True := x
theorem {global_ae} (_ : True) (x : True) : True := x
theorem {combine} (_ _ _ _ _ _ : True) : {merge.FIELD} := fun _ => rfl
"""
    adapter = f"""import Base
inductive Smoke.Tag (α : Type) where
  | save (x : α)
def Smoke.read {{α : Type}} (t : Smoke.Tag α) : α :=
  match t with | .save x => x
theorem {wrap} (proof : {merge.FIELD}) (n : Nat) :
    Smoke.read (.save n) = n := proof n
theorem {aux} (proof : {merge.GOOD}) (p : Prop) (hp : p) : p :=
  And.right (And.intro proof hp)
"""
    with tempfile.TemporaryDirectory() as d:
        env = dict(os.environ, LEAN_PATH=d, LEAN_NUM_THREADS="1",
                   ELAN_TOOLCHAIN="leanprover/lean4:v4.34.1")

        def compile_file(name, code):
            Path(d, name + ".lean").write_text(code)
            subprocess.run(["lean", "-j1", "-o", name + ".olean", name + ".lean"],
                           env=env, cwd=d, check=True)

        def export(name, targets):
            return subprocess.check_output([exporter, name, "--", *targets], env=env, cwd=d)

        compile_file("Base", base)
        compile_file("Adapter", adapter)
        pre = export("Base", [merge.FIELD, *merge.INPUTS])
        post = export("Adapter", [wrap, aux])
        joined, tail = io.BytesIO(), io.BytesIO()
        merge.merge(io.BytesIO(pre), io.BytesIO(post), joined)
        merge.merge(io.BytesIO(pre), io.BytesIO(post), tail, tail=True)
        assert joined.getvalue() == pre + tail.getvalue()
        # Verify the entire miniature export with the stock reader.
        path = Path(d, "tiny.ndjson")
        path.write_bytes(joined.getvalue())
        cmd = [checker, "--from-export", path]
        subprocess.run(cmd, check=True, cwd=d)
        # Replacing the proof of a universally quantified equality with
        # a proof of True must be rejected by the very same checker.
        records = [json.loads(line) for line in joined.getvalue().splitlines()]
        thms = [r["thm"] for r in records if "thm" in r]
        thms[-3]["value"] = thms[0]["value"]
        path.write_text("".join(json.dumps(r) + "\n" for r in records))
        rejected = subprocess.run(cmd, cwd=d, capture_output=True, text=True)
        if rejected.returncode == 0 or "rejects" not in rejected.stdout + rejected.stderr:
            raise RuntimeError(f"expected kernel rejection: {rejected}")
        print("The kernel rejected the altered proof as expected.")


if __name__ == "__main__":
    main(*sys.argv[1:])
