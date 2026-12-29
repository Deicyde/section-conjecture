#!/usr/bin/env python3
"""Generate the suffix and independently compare the imported interface.

Supply the *uncompressed* MIT Results-solution.ndjson on stdin, a fresh
output directory, the pinned comparison fragment and the extended reference.
Read the MIT stream once. Both the matcher and the linker see identical bytes.
An error at any stage invalidates the outputs.
"""
import argparse
from pathlib import Path
import subprocess
import sys

import compare
import merge


class Forward:
    def __init__(self, source, output):
        self.source = source
        self.output = output

    def copy(self, data):
        if data and self.output.write(data) != len(data):
            raise OSError('short write to matcher')
        return data

    def read(self, count):
        return self.copy(self.source.read(count))

    def readline(self):
        return self.copy(self.source.readline())


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    for name in ('matcher', 'reference', 'delta', 'out'):
        cli.add_argument(name, type=Path)
    a = cli.parse_args()
    a.out.mkdir()
    pairs = a.out / 'matches.txt'
    index = a.out / 'boundary.json'
    with pairs.open('xb') as p, a.delta.open('rb') as delta, \
            (a.out/'tail.ndjson').open('xb') as tail, index.open('x') as idx:
        with subprocess.Popen([str(a.matcher.resolve()), a.reference],
                              stdin=subprocess.PIPE, stdout=p) as proc:
            stream = Forward(sys.stdin.buffer, proc.stdin)
            merge.merge(stream, delta, tail, mit=True, tail=True, boundary=idx)
            proc.stdin.close()
            if proc.wait() != 0:
                raise RuntimeError('structural matcher failed')
    compare.compare(a.reference, pairs, a.delta, index)
    print('Imported declarations matched. Run prepare_tail.py to check the suffix.')


if __name__ == '__main__':
    main()
