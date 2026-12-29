#!/usr/bin/env python3
"""Authenticate the selected solution, collect new names and append one application."""
import hashlib
import json
from pathlib import Path
import sys
from merge import component, blocks, containing, nodes, policy, require

B = 'fe31390f079180f6690a353a98b821dda706e71235f4ac15a4d4b51135a485e1'
LIMIT = 20514150
LAW, TYPE, IMP, ROOT, GOAL = 18506675, 16078379, 20531456, 20516549, 1692882322
LABEL = 'sectionConjectureFor'
FRESH = 20531457
SPLIT = b'{"in":20514151,'


def prepare(src, dest):
    h = hashlib.sha256()
    prefix = {}
    indexes = set()
    suffix = bytearray()
    for buf in blocks(src):
        h.update(buf)
        for row in containing(buf, b'"in":'):
            n = row['in']
            key = component(row)
            require(n not in prefix and key not in indexes, 'repeated name')
            require(key[0] in prefix or key[0] == 0, 'orphan name')
            prefix[n] = key
            indexes.add(key)
        if not suffix:
            k = buf.find(b'\n' + SPLIT)
            if buf.startswith(SPLIT):
                k = -1
            elif k < 0:
                continue
            buf = buf[k+1:]
        suffix.extend(buf)
    require(h.hexdigest() == B and suffix, 'unrecognized selection')
    require(max(prefix) == IMP and (ROOT, LABEL) not in indexes, 'unexpected name table')
    require(prefix[ROOT] == (0, 'GlnComparison') and prefix[IMP] == (ROOT, 'ofLocalToGlobal'),
            'unexpected comparison namespace')
    require(prefix[TYPE] == (16074349, 'LocalToGlobal'), 'missing law in implication')
    require(LAW not in prefix, 'law proof present in selection')

    decls = set()
    needed = {FRESH: (ROOT, LABEL)}
    ie, il, nm = 1691763038, 23558, LIMIT
    expected = {
        1692882639: {'const': {'name': TYPE, 'us': []}},
        1692882642: {'forallE': {'name': 0, 'binderInfo': 'default', 'type': 1692882639, 'body': GOAL}},
    }
    has_goal = has_imp = False
    for line in suffix.splitlines():
        row = json.loads(line)
        if 'in' in row:
            require(row['in'] > nm, 'reused name index')
            nm = row['in']
        elif 'ie' in row:
            n = row.pop('ie')
            require(n > ie, 'reused expression index')
            ie = n
            if n in expected:
                require(row == expected.pop(n), 'unexpected implication type')
            if n == GOAL:
                require(set(row) == {'forallE'}, 'wrong goal')
                has_goal = True
        elif 'il' in row:
            require(row['il'] > il, 'reused level index')
            il = row['il']
        else:
            for tag, d in nodes(row):
                n = d['name']
                require(tag not in ('axiom', 'quot'), 'unexpected primitive')
                policy(tag, d, None, ())
                require(n in prefix and n > LIMIT and n not in decls, 'declaration name mismatch')
                decls.add(n)
                if n == IMP:
                    require(tag == 'thm' and d == dict(name=IMP, levelParams=[], type=1692882642,
                            value=1692882643, all=[IMP]), 'bad implication')
                    has_imp = True
    require(has_imp and has_goal and not expected and ie == 1692882643, 'incomplete implication')
    # Retain every prefix on the path to any new declaration, constructors
    # and recursors included, plus those of the law and the new theorem.
    for n in [*decls, ROOT, TYPE]:
        while n and n not in needed:
            needed[n] = prefix[n]
            n = prefix[n][0]
    with (dest / 'needed.ndjson').open('x') as out:
        for n, (p, atom) in sorted(needed.items()):
            print(json.dumps([n,p,atom],ensure_ascii=False), file=out)
    print('Selected SHA-256', h.hexdigest())
    print('First fresh name', LIMIT+1, 'new declarations', len(decls), 'prefixes', len(needed))
    print('Greatest new indices', nm, il, ie)
    print('Supplement bytes', len(suffix), 'SHA-256', hashlib.sha256(suffix).hexdigest())
    (dest / 'extension.ndjson').write_bytes(suffix)
    term = [
        {'in': FRESH, 'str': {'pre': ROOT, 'str': LABEL}},
        {'ie': ie+1, 'const': {'name': IMP, 'us': []}},
        {'ie': ie+2, 'const': {'name': LAW, 'us': []}},
        {'ie': ie+3, 'app': {'fn': ie+1, 'arg': ie+2}},
        {'thm': dict(name=FRESH, levelParams=[], type=GOAL, value=ie+3, all=[FRESH])},
    ]
    data = b''.join(json.dumps(row, separators=(',',':')).encode()+b'\n' for row in term)
    (dest / 'application.ndjson').write_bytes(data)
    print('Extension including application SHA-256', hashlib.sha256(suffix + data).hexdigest())


if __name__ == '__main__':
    prepare(sys.stdin.buffer, Path(sys.argv[1]))
