#!/usr/bin/env python3
"""Round-trip the application export and test extraction and kernel failure.

This smoke test only needs applications.ndjson from the comparison. It
does not need the MIT download. Pass the two binaries compiled by replay.sh
and one stock leanchecker executable as the remaining arguments.
"""
from pathlib import Path
import hashlib
import json
import subprocess
import sys
import tempfile

HASH = 'bc7c6a1b7d59c7c741b01248765cc030e99533a9b03674325f2be17190a78953'
EXTRACTED = '389960737c27bcbbc23f0e0b52bf693a8942ba065b218d76cd88aacd8088122d'


def sha(path):
    h = hashlib.sha256()
    with path.open('rb') as f:
        while block := f.read(1 << 20):
            h.update(block)
    return h.hexdigest()


def check(checker, file, expect):
    r = subprocess.run([checker, '--from-export', file], capture_output=True, text=True)
    text = r.stdout + r.stderr
    if expect:
        if r.returncode != 0 or 'accepts the solution' not in text:
            raise ValueError(text)
    elif r.returncode != 1 or "declaration type mismatch, 'Nat.add_comm'" not in text:
        raise ValueError(f'unexpected negative control: {text}')
    print(text.splitlines()[0])


def test(apps, pack, slicer, checker):
    if sha(apps) != HASH:
        raise ValueError('this test uses the pinned application file')
    with tempfile.TemporaryDirectory() as root:
        out = Path(root)
        prefix = out / 'apps'
        subset = out / 'proof.ndjson'
        names = out / 'roots'
        with apps.open('rb') as f:
            subprocess.run([pack, 'pack', prefix], stdin=f, check=True)
        with subset.open('wb') as g:
            subprocess.run([pack, 'unpack', prefix], stdout=g, check=True)
        if sha(subset) != HASH:
            raise ValueError('round trip changed an input row')

        def project(n):
            names.write_text(str(n) + '\n')
            with subset.open('wb') as f:
                subprocess.run([slicer, names, prefix], stdout=f, check=True)
            check(checker, subset, True)

        project(2202)
        # Re-select the already sparse export. Its expression ids
        # survive verbatim, including the final reference after a gap.
        original = subset.read_bytes()
        lines = original.splitlines()
        sparse = out / 'sparse'
        subprocess.run([pack, 'pack', sparse], input=original, check=True)
        again = subprocess.check_output([slicer, names, sparse])
        if again != original:
            raise ValueError('re-selecting a sparse proof changed its rows')
        th = json.loads(lines.pop())['thm']
        ids = {r['ie'] for line in lines if 'ie' in (r := json.loads(line))}
        if max(ids) < len(ids):
            raise ValueError('expected a gap in the arithmetic example')
        # A selected declaration must resolve all of its expression ids.
        broken = out / 'missing'
        short = b''.join(line for line in original.splitlines(keepends=True)
                         if json.loads(line).get('ie') != th['value'])
        subprocess.run([pack, 'pack', broken], input=short, check=True)
        fail = subprocess.run([slicer, '--stats', names, broken], capture_output=True)
        if fail.returncode != 1 or b'missing expression records' not in fail.stderr:
            raise ValueError(f'unexpected missing proof diagnostic: {fail.stderr}')
        if th['name'] != 2202:
            raise ValueError('failed to extract the arithmetic example')
        th['value'] = th['type']
        lines.append(json.dumps({'thm': th}, separators=(',', ':')).encode())
        subset.write_bytes(b'\n'.join(lines) + b'\n')
        check(checker, subset, False)

        # This exercises inductives whose first constant expression
        # precedes the inductive declaration record.
        project(362611)
        if sha(subset) != EXTRACTED:
            raise ValueError('changed proof dependency closure')


if __name__ == '__main__':
    test(*(Path(p).resolve() for p in sys.argv[1:]))
