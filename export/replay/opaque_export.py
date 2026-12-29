#!/usr/bin/env python3
"""Produce the stand-alone proof variant used by the bounded replay.

Usage: python3 opaque_export.py replay.plan.tags < original.ndjson > derived.ndjson
All rows other than the selected theorem headers are copied byte-for-byte.
A 1 changes {"thm":{...}} to {"opaque":{"isUnsafe":false,...}}.
There is no change to name, universe parameters, type id, value id or
mutual block. Every original proof value is required.
"""
import hashlib
import json
import sys
from pathlib import Path

OLD = b'{"thm":{'
NEW = b'{"opaque":{"isUnsafe":false,'


def blocks(stream):
    fragment = b''
    while data := stream.read(8 << 20):
        data = fragment + data
        i = data.rfind(b'\n') + 1
        fragment = data[i:]
        if i:
            yield data[:i]
    if fragment:
        raise ValueError('missing terminal newline')


def emit(source, dest, tags):
    original, derived = hashlib.sha256(), hashlib.sha256()
    k = changed = 0
    for data in blocks(source):
        original.update(data)
        out = bytearray()
        start = 0
        while (i := data.find(OLD, start)) >= 0:
            if i and data[i-1] != 10:
                raise ValueError('unexpected theorem header')
            end = data.index(b'\n', i)
            row = json.loads(data[i:end])
            if set(row) != {'thm'} or set(row['thm']) != {'name', 'levelParams', 'value', 'type', 'all'}:
                raise ValueError('unexpected header fields')
            if k >= len(tags) or tags[k] not in (0, 1):
                raise ValueError('missing or invalid flag')
            if tags[k]:
                out.extend(data[start:i])
                out.extend(NEW)
                out.extend(data[i+len(OLD):end+1])
                changed += 1
            else:
                out.extend(data[start:end+1])
            start = end+1
            k += 1
        out.extend(data[start:])
        derived.update(out)
        dest.write(out)
    dest.flush()
    if k != len(tags):
        raise ValueError('unused flags')
    print('Headers', k, 'made opaque', changed, file=sys.stderr)
    print('Original SHA-256', original.hexdigest(), file=sys.stderr)
    print('Derived SHA-256', derived.hexdigest(), file=sys.stderr)


if __name__ == '__main__':
    emit(sys.stdin.buffer, sys.stdout.buffer, Path(sys.argv[1]).read_bytes())
