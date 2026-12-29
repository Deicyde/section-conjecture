#!/usr/bin/env python3
"""Additional applications for a replay of all steps except local-to-global.

Input is the pinned suffix. Its declarations and indices are unchanged.
The three extra declarations expose one intermediate theorem and two
reductions. No constant is introduced for a hypothesis.
"""
import hashlib
import json
import sys
from pathlib import Path

SUFFIX = 'd110bee30c9de4327da6cd331453e257556d8b526b301352f10a3dd37c36154e'
# These name ids are specific to the published MIT export and the pinned suffix.
# Verify their paths again in the sliced export before accepting any result.
LAW, PAE, PUNCTURED = 16078379, 16078386, 16081575
PARENT = 20516549
LAST = 1692882629
GOAL = 1692882322
LOCAL, AE, ONCE, GLOBAL = 20531453, 20531454, 20531455, 20531456
PRIMITIVES = [52, 1892, 1899, 3032, 3033, 3034, 3035]


def emit(suffix, dest):
    data = Path(suffix).read_bytes()
    if hashlib.sha256(data).hexdigest() != SUFFIX:
        raise ValueError('wrong proof supplement')
    out = Path(dest)
    i = LAST

    def row(d):
        f.write(json.dumps(d, separators=(',', ':')).encode() + b'\n')

    def expr(tag, d):
        nonlocal i
        i += 1
        row({'ie': i, tag: d})
        return i

    def const(n):
        return expr('const', {'name': n, 'us': []})

    def app(a, b):
        return expr('app', {'fn': a, 'arg': b})

    def thm(n, t, v):
        row({'thm': {'name': n, 'levelParams': [], 'type': t, 'value': v, 'all': [n]}})

    def abstract(n, p, value):
        def binder(body):
            return {'name': 0, 'binderInfo': 'default', 'type': p, 'body': body}
        thm(n, expr('forallE', binder(GOAL)), expr('lam', binder(value)))

    with (out / 'extra.ndjson').open('xb') as f:
        for n, label in [(AE, 'almostAllPlaces'), (ONCE, 'ofOncePunctured'),
                         (GLOBAL, 'ofLocalToGlobal')]:
            row({'in': n, 'str': {'pre': PARENT, 'str': label}})
        # pAe_of_goodReductionForm (rr lib) goodReductionForm
        thm(AE, const(PAE), 1692882610)
        h = expr('bvar', 0)
        # portable_global (fieldForm_of_ae rr canon existence hom pAe h)
        def conclusion(proof):
            return app(1692882626, app(1692882623, proof))
        abstract(ONCE, const(PUNCTURED), conclusion(h))
        # lawAe_of_localToGlobal h completion_decomposition_inertia
        law = app(app(1692882613, h), 1692882612)
        abstract(GLOBAL, const(LAW), conclusion(law))
    with (out / 'roots.txt').open('x') as roots:
        print(*PRIMITIVES, LOCAL, AE, ONCE, GLOBAL, file=roots)
    with (out / 'local.txt').open('x') as roots:
        print(*PRIMITIVES, LOCAL, file=roots)


if __name__ == '__main__':
    emit(*sys.argv[1:])
