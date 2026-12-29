"""Run from the AnabLab checkout with its existing dependency cache.

The interface mode tests the transport theorem with the pinned definitions.
The isolate mode compiles both statements and replays the proof dependencies.
The solution mode requires the actual compiled gln solution and tests its
specialization. These checks report different targets.
"""
import argparse
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from emit_direct import source
from emit_interface_test import HERE, HASHES, REV
from emit_transport import transport


def check_log(log, targets):
    standard = {"propext", "Classical.choice", "Quot.sound"}
    for name in targets:
        theorem = "GlnComparison." + name
        pattern = re.escape("'" + theorem + "'") + (
            r"(?:\s+depends on axioms:\s*\[([^\]]*)\]|\s+does not depend on any axioms)"
        )
        found = list(re.finditer(pattern, log))
        if len(found) != 1:
            raise ValueError(f"Expected exactly one axiom report for {theorem}")
        used = {s.strip() for s in (found[0].group(1) or "").split(",") if s.strip()}
        if used - standard:
            raise ValueError(f"Additional axioms for {theorem}: {used - standard}")


TARGETS = ["place_iff", "direct_genus", "direct_unramified", "direct_of_fixes",
           "direct_of_fieldForm", "direct_of_goodReductionForm"]
STATEMENTS = ["SectionConjecture/Statement/FunctionFields", "PadicSection/Statement"]


def exact_source(repo, name):
    obj = f"{REV}:AnabelianGeometry/{name}.lean"
    data = subprocess.check_output(["git", "-C", str(repo), "show", obj])
    if hashlib.sha256(data).hexdigest() != HASHES[name]:
        raise ValueError(f"Unexpected source for {name}")
    return data


PATCHING = "AlgebraicGeometry/CurvesAndAbelianSchemes/Definitions/CommutativeAlgebra/PatchingSystem"
VALUATION = "ForMathlib/Valuation/Discrete/Basic"


def test_files(repo):
    """Test two conflicting names from the pinned solution without loading its closure."""
    def data(name):
        return subprocess.check_output(
            ["git", "-C", str(repo), "show", f"{REV}:{name}.lean"])

    patching = data(PATCHING)
    if hashlib.sha256(patching).hexdigest() != "85f17a28b63b70033861be88fa35cf0028de1e233541e6c5675210155a5445a0":
        raise ValueError("Unexpected patching system module")
    val = b"".join(data(VALUATION).splitlines(keepends=True)[:10])
    if hashlib.sha256(val).hexdigest() != "384c84714989a45acfe13bdaaa22344a7c773d6b63d1333c767217f6684a1e72":
        raise ValueError("Unexpected valuation declaration")
    imports = f"import GlnTransport\nimport {PATCHING.replace('/', '.')}\n"
    # Replace the compatibility import by the shared Mathlib and close the namespace.
    code = imports + "\n".join(val.decode().splitlines()[1:]) + "\nend Valuation\n"
    code += "#check Module.depth\n#check Valuation.ord\n"
    code += (HERE / "PackedCheck.lean").read_text().split("\n", 1)[1]
    return patching, code


def main(mode, repo, save_isolate=None):
    if save_isolate is not None:
        if mode != "isolate":
            raise ValueError("--save-isolate is available only in isolate mode")
        if save_isolate.exists():
            raise FileExistsError(save_isolate)
    repo = repo.resolve()
    env = os.environ.copy()
    env["LEAN_NUM_THREADS"] = "1"
    lib = repo / ".lake/build/lib/lean"
    if mode == "solution":
        sha = subprocess.check_output(["git", "-C", str(repo), "rev-parse", "HEAD"],
                                      text=True).strip()
        if sha != REV:
            raise ValueError("The gln checkout differs from the audited revision")
        for name in ["SectionConjecture/Statement/Main", *STATEMENTS]:
            entry = lib / f"AnabelianGeometry/{name}.olean"
            if not entry.is_file():
                raise FileNotFoundError(f"Compiled solution missing at {entry}")
        for name in STATEMENTS:
            if (repo / f"AnabelianGeometry/{name}.lean").read_bytes() != exact_source(repo, name):
                raise ValueError(f"Modified working tree statement {name}")
    if not env.get("LEAN_PATH"):
        env["LEAN_PATH"] = subprocess.check_output(
            ["lake", "env", "printenv", "LEAN_PATH"], text=True, env=env).strip()
    path = [str(Path(p).resolve()) for p in env["LEAN_PATH"].split(os.pathsep) if p]
    env["ELAN_TOOLCHAIN"] = Path("lean-toolchain").read_text().strip()
    with tempfile.TemporaryDirectory() as directory:
        work = Path(directory)
        if mode == "solution":
            path.insert(0, str(lib))
        env["LEAN_PATH"] = os.pathsep.join([str(work), *path])

        def run(*args, targets=()):
            print("Running lean -j1", *args, flush=True)
            result = subprocess.run(["lean", "-j1", *args], cwd=work, text=True, env=env,
                                    stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            print(result.stdout, end="", flush=True)
            result.check_returncode()
            check_log(result.stdout, targets)
            return result.stdout

        if mode == "interface":
            test = work / "DirectReplay.lean"
            test.write_text("\n\n".join(source(mode, repo)) + "\n")
            run(str(test), targets=TARGETS)
        else:
            if mode == "isolate":
                for name in STATEMENTS:
                    pathstem = f"AnabelianGeometry/{name}"
                    file = work / f"{pathstem}.lean"
                    file.parent.mkdir(parents=True, exist_ok=True)
                    file.write_bytes(exact_source(repo, name))
                    run("-o", f"{pathstem}.olean", f"{pathstem}.lean")
            (work / "AnabTransport.lean").write_text("\n\n".join(transport()) + "\n")
            run("-o", "AnabTransport.olean", "AnabTransport.lean", targets=TARGETS)
            log = run("--run", str(HERE / "PackComparison.lean"))
            for name in TARGETS[-2:]:
                if log.count(f"Checked identical theorem type for GlnComparison.{name}") != 1:
                    raise ValueError(f"Missing kernel replay report for {name}")
            subprocess.run(["leanchecker", "-v", "GlnTransport"], cwd=work, env=env, check=True)
            run(str(HERE / "PackedCheck.lean"), targets=["portable_global", "portable_local"])
            if mode == "isolate":
                patching, collision = test_files(repo)
                file = work / f"{PATCHING}.lean"
                file.parent.mkdir(parents=True, exist_ok=True)
                file.write_bytes(patching)
                run("-o", f"{PATCHING}.olean", f"{PATCHING}.lean")
                (work / "CheckNames.lean").write_text(collision)
                run("CheckNames.lean", targets=["portable_global", "portable_local"])
                if save_isolate is not None:
                    shutil.copyfile(HERE / "PackedCheck.lean", work / "PackedCheck.lean")
                    run("-o", "PackedCheck.olean", "PackedCheck.lean",
                        targets=["portable_global", "portable_local"])
                    shutil.copytree(work, save_isolate)
            if mode == "solution":
                run(str(HERE / "GlnToSection.lean"),
                    targets=["globalFixedPlace", "sectionConjectureFor", "goodReduction"])
                shutil.copyfile(HERE / "PackedCheck.lean", work / "PackedCheck.lean")
                run("-o", "PackedCheck.olean", "PackedCheck.lean",
                    targets=["portable_global", "portable_local"])
                run(str(HERE / "GlnCut.lean"), targets=["ofLocalToGlobal", "sectionConjectureFor"])
    if mode == "solution":
        print("Checked the combined solution and its axiom reports.")
    else:
        print("Checked implications only. FieldForm and GoodReductionForm are hypotheses.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("interface", "isolate", "solution"))
    parser.add_argument("repo", type=Path, help="path to constantterm/gln")
    parser.add_argument("--save-isolate", type=Path, metavar="NEW_DIR",
                        help="keep statement and comparison modules for the export test")
    args = parser.parse_args()
    main(args.mode, args.repo, args.save_isolate)
