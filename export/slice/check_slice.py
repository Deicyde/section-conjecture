#!/usr/bin/env python3
"""Inventory the replay slice, checking the supplement against the pinned source.

Use with merge.py, extra.py and the *unmodified* output of slice.cpp.
This is a cross-check of the selected statements, separate from kernel replay.
"""
from collections import Counter
import argparse
import hashlib
from pathlib import Path
import sys
import merge
import extra


def check_slice(src, suffix, extensions):
    data = suffix.read_bytes()
    merge.require(hashlib.sha256(data).hexdigest() == extra.SUFFIX, 'wrong supplement')
    # The extension is short and fully deterministic.
    import tempfile
    with tempfile.TemporaryDirectory() as tmp:
        extra.emit(suffix, tmp)
        more = extensions.read_bytes()
        merge.require(more == (Path(tmp) / 'extra.ndjson').read_bytes(), 'wrong applications')
    rows = iter((data + more).splitlines(keepends=True))
    paths = merge.Names()
    wanted = {
        merge.LAW + 'LocalToGlobal': ('def', extra.LAW),
        merge.F + 'PAe': ('def', extra.PAE),
        merge.F + 'OncePuncturedCaseAlmostEverywhere': ('def', extra.PUNCTURED),
        merge.OUTPUTS[2]: ('thm', extra.LOCAL),
        merge.G + 'almostAllPlaces': ('thm', extra.AE),
        merge.G + 'ofOncePunctured': ('thm', extra.ONCE),
        merge.G + 'ofLocalToGlobal': ('thm', extra.GLOBAL),
        merge.FIELD: ('def', None),
        merge.GOOD: ('def', None),
        'SectionConjecture.SectionConjectureFor': ('def', None),
        **{n: ('thm', None) for n in merge.INPUTS if n != merge.LAW + 'localToGlobal'},
        **{n: ('axiom', None) for n in merge.STANDARD},
    }
    names = {paths.symbol(k): v for k, v in wanted.items()}
    excluded = {paths.symbol(n) for n in (merge.LAW + 'localToGlobal', *merge.OUTPUTS[:2])}
    standard = {paths.symbol(x) for x in merge.STANDARD}
    encountered = set()
    declarations = Counter()
    first = src.readline()
    merge.require(merge.header(first) == dict(version='4.34.1',
                  githash='5045d0056413266e57c625dcd7c365b10e377c52'), 'unexpected Lean build')
    digest = hashlib.sha256(first)
    tail = False
    n = transferred = 0
    for block in merge.blocks(src):
        digest.update(block)
        for row in merge.containing(block, b'"in":'):
            merge.require(n < row['in'], 'names out of order')
            n = row['in']
            paths.match(row)
        for row in merge.containing(block, b'"levelParams":'):
            for kind, d in merge.nodes(row):
                declarations[kind] += 1
                k = paths.matched.get(d['name'])
                merge.policy(kind, d, k, standard)
                merge.require(k not in excluded, 'unexpected full global result')
                if k in names:
                    label = paths.display(k)
                    mode, index = names[k]
                    merge.require(k not in encountered and kind == mode, f'wrong kind for {label}')
                    merge.require(index is None or index == d['name'], f'wrong id for {label}')
                    encountered.add(k)
        if not tail:
            if n <= 20514150:
                continue
            pos = block.find(b'{"in":20514151,')
            merge.require(pos >= 0, 'unexpected supplement boundary')
            block = block[pos:]
            tail = True
        for raw in block.splitlines(keepends=True):
            for expected in rows:
                if expected == raw:
                    break
            else:
                raise ValueError('unexpected or reordered supplement record')
            transferred += 1
    missing = [paths.display(k) for k in names if k not in encountered]
    merge.require(not missing and tail and transferred, f'missing records {missing}')
    print('Raw slice SHA-256', digest.hexdigest())
    print('Declaration counts', dict(declarations))
    print('Only axioms', sorted(merge.STANDARD))
    print('Verified selected supplement rows in original order:', transferred)
    print('Included all ten gln inputs used before local-to-global')
    print('Checked names and indices of the three proposition definitions and four target theorems')


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('suffix', type=Path)
    cli.add_argument('extensions', type=Path)
    args = cli.parse_args()
    check_slice(sys.stdin.buffer, args.suffix, args.extensions)
