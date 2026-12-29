#!/usr/bin/env python3
"""Test the driver on the pinned conditional comparison, including rejection.

Pass the archive binary, lifetime binary, streamCheck and testFrontier,
then the uncompressed applications.ndjson. No external proof is needed.
"""
from opaque_export import emit
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile


def digest(path):
    with path.open('rb') as f:
        h = hashlib.sha256()
        while chunk := f.read(1 << 20):
            h.update(chunk)
    return h.hexdigest()


def reject(command, expected):
    run = subprocess.run(command, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    if run.returncode == 0 or expected not in run.stdout:
        raise RuntimeError(run.stdout)
    print('Rejected', expected, flush=True)


def main(archive, lifetime, checker, tests, apps):
    if digest(apps) != 'bc7c6a1b7d59c7c741b01248765cc030e99533a9b03674325f2be17190a78953':
        raise ValueError('wrong conditional comparison')
    with tempfile.TemporaryDirectory() as scratch:
        x = Path(scratch)
        root = x / 'names'
        root.write_text('362611\n')
        plan = x / 'plan'
        stem = x / 'app'
        with apps.open('rb') as f:
            subprocess.run([archive, 'pack', stem], stdin=f, check=True)
        subprocess.run([lifetime, '3', '8685447', '362611', root, plan, stem], check=True)
        subprocess.run([tests, apps, '49280'], check=True)

        # Each damaged file contains a full first batch. Its specific
        # failure must come from the parser or kernel, before EOF.
        bad = x / 'bad'
        dup = x / 'dup'
        changed = False
        with apps.open('rb') as f, bad.open('wb') as a, dup.open('wb') as b:
            for i in range(786432):
                line = f.readline()
                b.write(b'{"ie":0,"sort":1}\n' if i == 8 else line)
                if line.startswith(b'{"thm":') and b'"name":2202,' in line:
                    row = json.loads(line)
                    row['thm']['value'] = row['thm']['type']
                    line = json.dumps(row, separators=(',', ':')).encode() + b'\n'
                    changed = True
                a.write(line)
        if not changed:
            raise ValueError('missing arithmetic test case')
        reject([checker, plan, dup], 'Expr index 0 bound twice')
        reject([checker, plan, bad], "declaration type mismatch, 'Nat.add_comm'")
        subprocess.run([checker, plan, apps, 'CheckedBoundary.GlnComparison.goodReduction'], check=True)
        derived = x / 'derived'
        with apps.open('rb') as f, derived.open('wb') as g:
            emit(f, g, (x / 'plan.tags').read_bytes())
        if digest(derived) != '79a3da066ba117defbba9e9f14ad95d76e03c50baf27bf767231e4fa9d84147e':
            raise ValueError('wrong adapted control')
        subprocess.run(['leanchecker', '--from-export', derived], check=True)


if __name__ == '__main__':
    main(*(Path(a).resolve() for a in sys.argv[1:]))
