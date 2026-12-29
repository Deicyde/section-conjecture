"""Emit an isolated Lean check using pinned definitions or the linked solution.

Use "interface GLN" to test the implication with the exact definitions.
Use "solution" with the replayed GlnTransport module and the compiled gln solution.
Run from the directory containing the AnabLab checkout or via lake env lean.
"""

import argparse
from pathlib import Path

from emit_interface_test import HERE, definitions


def body(filename):
    text = (HERE / filename).read_text()
    return "\n".join(line for line in text.splitlines() if not line.startswith("import "))


def source(mode, repo=None):
    if mode == "solution":
        yield (HERE / "GlnToSection.lean").read_text().strip()
        return
    parts = ("FixedValuationBridge.lean", "KahlerGenus.lean")
    imports = [
        line
        for name in parts
        for line in (HERE / name).read_text().splitlines()
        if line.startswith("import ")
    ]
    yield "\n".join(dict.fromkeys(imports))
    for name in parts:
        yield body(name).split("#print axioms", 1)[0].strip()
    if mode == "interface":
        for name in ("SectionConjecture/Statement/FunctionFields", "PadicSection/Statement"):
            yield definitions(repo, name, None).strip() + "\nend"
    yield body("GlnDirect.lean").strip()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("interface", "solution"))
    parser.add_argument("repo", nargs="?", type=Path)
    args = parser.parse_args()
    if args.mode == "interface" and args.repo is None:
        parser.error("interface requires a path to the pinned gln checkout")
    print("\n\n".join(source(args.mode, args.repo)))
