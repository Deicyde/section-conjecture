#!/usr/bin/env python3
"""Check binding depth independently of Lean, including the final application."""
from array import array
import json
from pathlib import Path
import sys

from merge import nodes, require, nat

START = 1691763039
GOAL = 1692882322
IMP = 20531456
LAW = 18506675
RESULT = 20531457


class Depths:
    """Minimum number of outer binders needed for an expression to be closed."""
    def __init__(self):
        self.depths = array('q', [-1]) * (1692882647 - START)
        self.count = 0

    def need(self, index):
        i = nat(index) - START
        require(0 <= i < len(self.depths) and self.depths[i] >= 0,
                f'unknown expression {index}')
        return self.depths[i]

    def add(self, row):
        index = nat(row.pop('ie'))
        i = index - START
        require(0 <= i < len(self.depths) and self.depths[i] == -1, 'reused id')
        ((tag, v),) = row.items()
        if tag in ('const', 'sort', 'natVal', 'strVal'):
            n = 0
        elif tag == 'bvar':
            n = nat(v) + 1
        elif tag == 'app':
            n = max(self.need(v['fn']), self.need(v['arg']))
        elif tag in ('letE', 'lam', 'forallE'):
            n = max(self.need(v['type']), self.need(v['body']) - 1)
            if tag == 'letE':
                n = max(n, self.need(v['value']))
        elif tag == 'proj':
            n = self.need(v['struct'])
        elif tag == 'mdata':
            n = self.need(v['expr'])
        else:
            raise ValueError(f'unknown expression {tag}')
        self.depths[i] = n
        self.count += 1

    def declaration(self, row):
        for kind, d in nodes(row):
            require(self.need(d['type']) == 0, f'open type {d["name"]}')
            if kind in ('def', 'opaque', 'thm'):
                require(self.need(d['value']) == 0, f'open value {d["name"]}')
            if kind == 'recs':
                for rule in d['rules']:
                    require(self.need(rule['rhs']) == 0, 'open recursor rule')


def check(dest):
    table = Depths()
    with (dest / 'extension.ndjson').open('rb') as f:
        for line in f:
            row = json.loads(line)
            if 'ie' in row:
                table.add(row)
            elif 'in' not in row and 'il' not in row:
                table.declaration(row)
    require(table.need(GOAL) == 0, 'open codomain')
    data = (dest / 'application.ndjson').read_bytes()
    name, f, x, fx, result = [json.loads(line) for line in data.splitlines()]
    require(name == {'in': RESULT, 'str': {'pre': 20516549, 'str': 'sectionConjectureFor'}},
            'wrong theorem name')
    require(f['const'] == {'name': IMP, 'us': []} and x['const'] == {'name': LAW, 'us': []},
            'wrong constants')
    require(fx['app'] == {'fn': f['ie'], 'arg': x['ie']}, 'wrong application')
    require(result == {'thm': dict(name=RESULT, type=GOAL, value=fx['ie'], levelParams=[],
                                    all=[RESULT])}, 'wrong conclusion')
    for row in (f, x, fx):
        table.add(row)
    table.declaration(result)
    print('Checked binding depth on', table.count, 'expressions')
    print('All extension types, values and recursor rules closed')
    print('Closed codomain', GOAL, 'and final application', IMP, LAW)


if __name__ == '__main__':
    check(Path(sys.argv[1]))
