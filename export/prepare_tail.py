#!/usr/bin/env python3
"""Prepare sparse input for CheckTail.lean and run validate_tail's independent audit.

    python3 prepare_tail.py boundary.json delta.ndjson tail.ndjson sparse.ndjson

Use uncompressed inputs and a fresh output path. The sparse file prepends
the fragment metadata and the authenticated scan's referenced base names to
the unchanged suffix. It contains neither the base proofs nor their types.
Only the hash-map reader in lean4export is expected to accept these sparse
indices. This file is not a standalone proof or a replacement for the base.
"""
import argparse
import json
from pathlib import Path
import sys

from validate_tail import Audit, Boundary, inventory, parse


def write_prefix(out, src, boundary):
    out.write(src.readline())
    src.seek(0)
    indices = {(): 0}
    for idx, path in sorted(boundary.by_id.items()):
        if idx == 0:
            continue
        parent = indices[path[:-1]]
        atom = path[-1]
        if type(atom) is str:
            row = {"in": idx, "str": {"pre": parent, "str": atom}}
        else:
            row = {"in": idx, "num": {"pre": parent, "i": atom}}
        out.write(json.dumps(row, ensure_ascii=False, separators=(",", ":")).encode() + b"\n")
        indices[path] = idx
    print(f"Prepended {len(indices) - 1} referenced base names")


def copy_suffix(out, tail):
    for line in tail:
        out.write(line)
        yield parse(line)


def main():
    cli = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    for label in ("boundary", "delta", "tail", "output"):
        cli.add_argument(label, type=Path)
    args = cli.parse_args()
    with args.delta.open("rb") as src, args.tail.open("rb") as tail:
        paths, decl = inventory(src)
        boundary = Boundary(parse(args.boundary.read_bytes()), paths, decl)
        out = args.output.open("xb")
        try:
            with out:
                write_prefix(out, src, boundary)
                Audit(boundary, decl).verify(src, copy_suffix(out, tail))
        except BaseException:
            args.output.unlink(missing_ok=True)
            raise
    print("Wrote sparse input for CheckTail.lean")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, IndexError, KeyError, TypeError, StopIteration) as err:
        sys.exit(f"readback preparation failed ({type(err).__name__}): {err}")
