#!/usr/bin/env python3
"""Count declarations and enforce the axiom list on lean4export's ordinary
unmodified, single-line output. For the conditional application export only.
This inventory complements the independent checker and is not a parser for
untrusted files. Feed uncompressed NDJSON on standard input.
"""
from collections import Counter
import hashlib
import sys
import merge


def main(src):
    paths = merge.Names()
    names = ['CheckedBoundary.' + x for x in merge.OUTPUTS]
    roots = {paths.symbol(x): x for x in names}
    standard = {paths.symbol(x): x for x in merge.STANDARD}
    seen = set()
    declarations = Counter()
    first = src.readline()
    if merge.header(first) != dict(version='4.34.1', githash='5045d0056413266e57c625dcd7c365b10e377c52'):
        raise ValueError('unexpected Lean version')
    digest = hashlib.sha256(first)
    count = 0
    for block in merge.blocks(src):
        digest.update(block)
        for row in merge.containing(block, b'"in":'):
            count += 1
            merge.require(count == row['in'], 'name order changed')
            paths.match(row)
        for row in merge.containing(block, b'"levelParams":'):
            for kind, d in merge.nodes(row):
                declarations[kind] += 1
                k = paths.matched.get(d['name'])
                merge.policy(kind, d, k, standard)
                if k in standard or k in roots:
                    merge.require(k not in seen, 'duplicate tracked name')
                    expected = 'axiom' if k in standard else 'thm'
                    merge.require(kind == expected, 'changed declaration kind')
                    seen.add(k)
    merge.require(seen == standard.keys() | roots.keys(), 'missing application or axiom')
    print('Conditional export SHA-256', digest.hexdigest())
    print('Declaration counts', dict(declarations))
    print('Axioms', sorted(standard.values()))
    print('Applications', sorted(roots.values()))


if __name__ == '__main__':
    main(sys.stdin.buffer)
