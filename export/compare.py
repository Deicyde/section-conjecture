#!/usr/bin/env python3
"""Add expected input types to the reference or compare against match.cpp output.

These expectations are comparison data only. Never load them as Lean declarations.
"""
import argparse
import collections
import copy
import json
from pathlib import Path
import shutil
import merge

F = merge.F
H = merge.RR + 'RiemannRochHypotheses'
R = F + 'RiemannRochStatement'
C = F + 'Canon'
E = F + 'RiemannExistenceStatement'
M = F + 'MochizukiHomTheorem'
T = merge.LAW + 'LocalToGlobal'
D = F + 'D'
P = F + 'PAe'
O = F + 'OncePuncturedCaseAlmostEverywhere'
# In merge.INPUTS order. Each tuple describes a right-associated arrow.
EXPECT = [(H,), (H, R), (H, C), (E,), (M,), (merge.GOOD,), (T,), (D,),
          (R, merge.GOOD, P), (T, D, O), (R, C, E, M, P, O, merge.FIELD)]


def prepare(path, out):
    names = merge.Names()
    with path.open('rb') as src:
        _, _, declared = merge.inventory(src, names)
        start = len(names.parts)
        size = sum(b'"ie":' in raw for raw in src)
    for q in (merge.FIELD, merge.GOOD):
        k = names.symbol(q)
        merge.require(k in declared and declared[k][:2] == ('def', 0), f'missing {q}')
    for q in (*merge.INPUTS, *(q for typ in EXPECT for q in typ)):
        names.symbol(q)
    with path.open('rb') as src, out.open('xb') as dst:
        shutil.copyfileobj(src, dst)
        for k in range(start, len(names.parts)):
            parent, atom = names.parts[k]
            merge.emit(dst, {'in': k, 'str': {'pre': parent, 'str': atom}})
        def expr(tag, d):
            nonlocal size
            size += 1
            merge.emit(dst, {'ie': size-1, tag: d})
            return size-1
        for symbol, shape in zip(merge.INPUTS, EXPECT, strict=True):
            result = None
            for prop in reversed(shape):
                k = expr('const', {'name': names.symbol(prop), 'us': []})
                result = k if result is None else expr('forallE', {
                    'type': k, 'body': result, 'binderInfo': 'default', 'name': 0})
            k = names.symbol(symbol)
            merge.require(k not in declared, f'unexpected local theorem {symbol}')
            merge.emit(dst, {'thm': {'name': k, 'type': result, 'levelParams': []}})
    print(f'Extended reference with {len(EXPECT)} expected signatures')


def names_and_decls(path):
    # A tuple retains component boundaries even for escaped Lean names.
    names = [()]
    ds = {}
    with path.open('rb') as src:
        meta = merge.header(src.readline())
        for raw in src:
            if b'"in":' in raw:
                row = merge.parse(raw)
                if 'in' in row:
                    par, atom = merge.component(row)
                    merge.require(row['in'] == len(names), 'unordered name')
                    names.append(names[par]+(atom,))
            elif b'"levelParams":' in raw:
                for kind, d in merge.nodes(merge.parse(raw)):
                    k = d['name']
                    merge.require(k not in ds, f'duplicate reference {names[k]}')
                    ds[k] = (kind, d)
    return meta, names, ds


def boundary(delta, expected):
    _, names, internal = names_and_decls(delta)
    literals = {('Nat',), ('String','ofList'), ('Char','ofNat')}
    refs = set()
    with delta.open('rb') as src:
        for line in src:
            if b'"const":' in line or b'"proj":' in line:
                row = merge.parse(line)
                if 'const' in row:
                    refs.add(names[row['const']['name']])
                if 'proj' in row:
                    refs.add(names[row['proj']['typeName']])
    external = refs.difference(names[k] for k in internal)
    absent = (external | literals).difference(expected)
    merge.require(not absent, f'absent from reference: {sorted(map(str, absent))[:8]}')
    print(f'Covered {len(external | literals)} external dependencies including literal primitives')
    return external


def canonical(kind, raw, n, e):
    d = copy.deepcopy(raw)
    if kind in ('thm', 'opaque'):
        d.pop('value', None)
        d.pop('all', None)
    d['name'] = n(d['name'])
    d['type'] = e(d['type'])
    if 'value' in d:
        d['value'] = e(d['value'])
    for key in ('levelParams', 'all', 'ctors'):
        if key in d:
            d[key] = list(map(n, d[key]))
    if 'induct' in d:
        d['induct'] = n(d['induct'])
    for rule in d.get('rules', []):
        rule['ctor'] = n(rule['ctor'])
        rule['rhs'] = e(rule['rhs'])
    return kind, d


def compare(reference, matches, delta=None, index=None):
    meta, names, ref = names_and_decls(reference)
    expected = {names[k] for k in ref}
    parameters = set()
    prop = None
    if delta:
        parameters = {names.index(tuple(name.split('.'))) for name in (H, R, C, E, M, T, D, P, O)}
        with reference.open('rb') as r:
            prop = next(merge.parse(raw)['ie'] for raw in r if b'"sort":0' in raw
                        and merge.parse(raw).get('sort') == 0)
        for s in merge.INPUTS:
            merge.require(tuple(s.split('.')) in expected, f'missing required type {s}')
        required = boundary(delta, expected)
    n = {0: 0}
    e = {}
    aliases = {}
    num = collections.Counter()
    seen = set()
    failed = []
    status = 0
    with matches.open('rb') as src:
        for row in src:
            if row.startswith((b'base ', b'input ')):
                k, hdr = row.split(b' ', 1)
                merge.require((k, status) in ((b'base', 0), (b'input', 2)), 'invalid header')
                merge.require(merge.header(hdr) == meta, 'compiler mismatch')
                status += 1
            elif row.startswith(b'end '):
                merge.require(status in (1, 3), 'unexpected end marker')
                counts = list(map(int, row.split()[1:]))
                status += 1
            elif row.startswith(b'{'):
                merge.require(status == 3, 'declaration outside stream')
                for kind, d in merge.nodes(merge.parse(row)):
                    k = n.get(d['name'])
                    if k in parameters:
                        merge.require(e.get(d['type']) == prop and not d['levelParams'],
                                      f'not a closed proposition: {names[k]}')
                        parameters.remove(k)
                    if k not in ref:
                        continue
                    merge.require(k not in seen, 'duplicate declaration')
                    seen.add(k)
                    num[kind] += 1
                    got = canonical(kind, d, n.get, e.get)
                    want = canonical(*ref[k], lambda x: x, lambda x: aliases.get(x, x))
                    if got != want:
                        bad = [key for key in want[1].keys() | got[1].keys()
                               if want[1].get(key) != got[1].get(key)]
                        failed.append((names[k], 'mismatch', got[0], want[0], bad))
            else:
                tag, i, j = row.split()
                if tag == b're':
                    aliases[int(i)] = int(j)
                elif tag == b'n':
                    n[int(i)] = int(j)
                elif tag == b'e':
                    e[int(i)] = int(j)
                else:
                    merge.require(tag == b'l', 'bad map entry')
    merge.require(status == 4, 'incomplete comparison')
    if index:
        b = json.loads(index.read_text())
        merge.require(b['base_hash'] == merge.MIT_SHA256 and counts ==
                      [b['counts'][i] for i in ('in', 'il', 'ie')], 'solution count mismatch')
        if delta:
            import validate_tail
            with delta.open('rb') as src:
                paths, declared = validate_tail.inventory(src)
            table = validate_tail.Boundary(b, paths, declared)
            # Compare the independent id maps on every base declaration
            # used as a constant or projection. Ignore unrelated binders.
            checked = set()
            for key in table.base:
                idx = b['names'][key]
                symbol = table.by_id[idx]
                if symbol in expected:
                    merge.require(idx in n and names[n[idx]] == symbol,
                                  f'wrong solution index for {symbol}')
                    checked.add(symbol)
            merge.require(set(tuple(s.split('.')) for s in merge.INPUTS) <= checked,
                          'incomplete input name check')
            merge.require(required <= checked, 'incomplete check of external reference ids')
            print(f'Confirmed {len(checked)} base declaration ids in both scans')
    merge.require(not parameters, f'unmatched proposition declarations: {parameters}')
    absent = ref.keys() - seen
    for k in sorted(absent):
        failed.append((names[k], 'missing'))
    print(f'Found {len(seen)}/{len(ref)} declarations', dict(num))
    if failed:
        for err in failed[:30]:
            print(err)
        raise ValueError(f'{len(failed)} total mismatches, of which {len(absent)} missing')
    print('Matched all types, definition bodies and inductive reduction rules')
    if delta:
        print('Matched all 11 required gln theorem signatures')


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cmd = cli.add_subparsers(dest='mode', required=True)
    p = cmd.add_parser('prepare')
    p.add_argument('manifest', type=Path)
    p.add_argument('reference', type=Path)
    c = cmd.add_parser('check')
    c.add_argument('reference', type=Path)
    c.add_argument('matches', type=Path)
    c.add_argument('--delta', type=Path)
    c.add_argument('--index', type=Path)
    args = cli.parse_args()
    if args.mode == 'prepare':
        prepare(args.manifest, args.reference)
    else:
        compare(args.reference, args.matches, args.delta, args.index)
