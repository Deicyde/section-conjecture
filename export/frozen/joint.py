"""Verify the joint kernel input as the ordered union of both verified selections."""
from contextlib import contextmanager
from hashlib import sha256
from pathlib import Path
import subprocess
import sys


@contextmanager
def stream(path, expected):
    digest = sha256()
    with subprocess.Popen(["zstd", "-dc", str(path)], stdout=subprocess.PIPE) as proc:
        def rows():
            for line in proc.stdout:
                digest.update(line)
                yield line

        try:
            yield rows()
        finally:
            proc.stdout.close()
        if proc.wait() or digest.hexdigest() != expected:
            raise ValueError(f"decompression or digest mismatch for {path}")


def audit(implication, restoration, joined):
    here = Path(__file__).resolve().parent
    extra = [
        (here.parent / "cut" / "application.ndjson").read_bytes().splitlines(True)[1],
        (here / "restore.ndjson").read_bytes().splitlines(True)[-4],
        *(here / "fromLaw.ndjson").read_bytes().splitlines(True)
    ]
    observed = []
    left = next(implication)
    right = next(restoration)
    common = 0
    for n, line in enumerate(joined, 1):
        l, r = line == left, line == right
        if l:
            left = next(implication, None)
        if r:
            right = next(restoration, None)
        if l and r:
            common += 1
        elif not l and not r:
            if len(observed) >= len(extra) or line != extra[len(observed)]:
                raise ValueError(f"unexpected record {n}: {line[:180]!r}")
            observed.append(line)
    if left or right or observed != extra:
        raise ValueError("incomplete merge")
    print(f"All {n} records accounted for, including {common} shared rows.")
    print("Two constant references and seven records for GlnShared.fromLaw.")


def main():
    if len(sys.argv) != 4:
        sys.exit("usage: python3 joint.py selected.ndjson.zst recovered.ndjson.zst joined.ndjson.zst")
    with stream(sys.argv[1], "fe31390f079180f6690a353a98b821dda706e71235f4ac15a4d4b51135a485e1") as a, \
         stream(sys.argv[2], "50a508ef93a4ffbb7b63db05cc97a72fd03b733e9b8b979421dc7803ccce9a6a") as b, \
         stream(sys.argv[3], "85ccf1120f38f2e0f433caf0c92615a2f372a279d107d5ff84ecb54f7769c578") as j:
        audit(a, b, j)
    print("All three SHA-256 digests match.")


if __name__ == "__main__":
    main()
