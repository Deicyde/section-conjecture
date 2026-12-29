"""Run from the AnabLab checkout with its existing dependency cache.

The interface mode tests the transport theorem with the pinned definitions.
The solution mode requires the actual compiled gln solution and tests its
specialization. These two checks report different targets.
"""
import argparse
import os
from pathlib import Path
import re
import subprocess
import tempfile

from emit_direct import source
from emit_interface_test import REV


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


def main(mode, repo):
    env = os.environ.copy()
    env["LEAN_NUM_THREADS"] = "1"
    targets = ["direct_genus", "direct_unramified", "direct_of_fixes",
               "direct_of_fieldForm", "direct_of_goodReductionForm"]
    if mode == "solution":
        sha = subprocess.check_output(["git", "-C", str(repo), "rev-parse", "HEAD"],
                                      text=True).strip()
        if sha != REV:
            raise ValueError("The gln checkout differs from the audited revision")
        lib = repo / ".lake/build/lib/lean"
        entry = lib / "AnabelianGeometry/SectionConjecture/Statement/Main.olean"
        if not entry.is_file():
            raise FileNotFoundError(f"Compiled solution missing at {entry}")
        targets += ["globalFixedPlace", "sectionConjectureFor", "goodReduction"]
    if not env.get("LEAN_PATH"):
        env["LEAN_PATH"] = subprocess.check_output(
            ["lake", "env", "printenv", "LEAN_PATH"], text=True, env=env).strip()
    if mode == "solution":
        env["LEAN_PATH"] = str(lib.resolve()) + os.pathsep + env["LEAN_PATH"]
    with tempfile.TemporaryDirectory() as directory:
        test = Path(directory) / "Comparison.lean"
        test.write_text("\n\n".join(source(mode, repo)) + "\n")
        result = subprocess.run(["lean", "-j1", str(test)], text=True, env=env,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        print(result.stdout, end="", flush=True)
        result.check_returncode()
        check_log(result.stdout, targets)
    if mode == "interface":
        print("Checked implications only. FieldForm and GoodReductionForm are hypotheses.")
    else:
        print("Checked the combined solution and its axiom reports.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("interface", "solution"))
    parser.add_argument("repo", type=Path, help="path to constantterm/gln")
    args = parser.parse_args()
    main(args.mode, args.repo)
