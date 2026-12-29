#!/usr/bin/env python3
"""Generate a data-only signature exporter from the pinned lean4export.

Run in the lean4export checkout populated by fragment.sh. The binary uses
the same import environment and reachable boundary as Delta. It follows
every definition, type, inductive block and reduction rule. Proofs and
opaque bodies do not participate in kernel reduction. They remain in the
original solution, where they require independent kernel verification.
"""
import hashlib
from pathlib import Path

src = Path('Export.lean').read_text()
if hashlib.sha256(src.encode()).hexdigest() != '6e9f24262253678960b05b8392a1774a3cbf36b21ed2fc1b834906659b8ca95a':
    raise ValueError('unexpected lean4export source revision')
i = src.index('  | .opaqueInfo val =>')
j = src.index('  | .quotInfo _ =>', i)
middle = src[i:j]
for line in ('    dumpDeps val.value\n', '        ("value", ← dumpExpr val.value),\n'):
    if middle.count(line) != 2:
        raise ValueError('unexpected opaque/theorem serialization')
    middle = middle.replace(line, '')
source = src[:i] + middle + src[j:]
delta = Path('Delta.lean').read_text()
marker = '    modify fun st => { st with visitedConstants := shared }'
if delta.count(marker) != 1:
    raise ValueError('unexpected fragment source')
delta = delta[delta.index('private def index '):delta.index(marker)]
target = '-- Derived from lean4export v4.34.0 (Apache-2.0). Signatures omit theorem and opaque bodies.\n'
target += source + '\n' + delta + '    dumpMetadata\n    for c in shared.toList do dumpConstant c\n'
Path('Manifest.lean').write_text(target)
