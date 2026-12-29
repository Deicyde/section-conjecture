#!/usr/bin/env python3
"""Check the exact bytes supplied as input to the checker."""
import hashlib
import sys

EXPECTED = {
    'base': 'c3072ccce91fe4e6e9cd4019a5508ec39d721cca6058f24f0f20f2fb586dc5c7',
    'tail': '91a5c57d9ae171e2380bcae21b4406e44568c3a84c9872a53e85fd3897dd92af',
}


def transfer(source, dest, part):
    digest = hashlib.sha256()
    while chunk := source.read(1 << 20):
        digest.update(chunk)
        dest.write(chunk)
    dest.flush()
    value = digest.hexdigest()
    if value != EXPECTED[part]:
        raise ValueError(f'unexpected digest for {part}: {value}')
    print(part, value, file=sys.stderr, flush=True)


if __name__ == '__main__':
    transfer(sys.stdin.buffer, sys.stdout.buffer, sys.argv[1])
