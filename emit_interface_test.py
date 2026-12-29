"""Emit a transient Lean test using three audited gln statement fragments.

Run from an AnabLab checkout with its cached Lean imports. The sole argument
is the path to the gln checkout. No gln project scripts or oleans are loaded.
Only the pinned source text is used. The comparison assumes four theorems.
"""
import hashlib
import pathlib
import subprocess
import sys

HERE = pathlib.Path(__file__).resolve().parent
REV = '9924a353b78b2920c20fdf585ae0e302d6206451'
ROOT = 'AnabelianGeometry/'
HASHES = {
    'PadicSection/Statement': '2f920a249ec3f7f79d3fe8978fd25e3a7304cefdcd31c0b62b42361a4b89bf48',
    'SectionConjecture/Statement/FunctionFields': '5422a73aa852f2923e672118b97cde3ee797669f1144b378a53af0dcd5ed4dc2',
    'SectionConjecture/Statement/ConstantReduction': 'adb272b87a3c21d070343ab5bba9e4d6a7bb1d6f0e39a9e5cf4212f9d8179e3b',
}


def definitions(repo, name, last_line):
    path = f'{REV}:{ROOT}{name}.lean'
    content = subprocess.check_output(['git', '-C', repo, 'show', path])
    if hashlib.sha256(content).hexdigest() != HASHES[name]:
        raise ValueError(f'Unexpected source for {name}')
    # The import line is replaced by the imports in FixedValuationBridge.
    return '\n'.join(content.decode().splitlines()[1:last_line])


def main(repo):
    bridge = (HERE / 'FixedValuationBridge.lean').read_text()
    proof = bridge.split('#print axioms', 1)[0].strip()
    check = (HERE / 'GlnInterfaceCheck.lean').read_text()
    body = '\n'.join(l for l in check.splitlines() if not l.startswith('import '))
    defs = (definitions(repo, 'SectionConjecture/Statement/FunctionFields', 46) + '\nend\n' +
            definitions(repo, 'SectionConjecture/Statement/ConstantReduction', 45) +
            '\nend SectionsAndComplements.FunctionField₂\nend\n' +
            definitions(repo, 'PadicSection/Statement', None) + '\nend')
    print(proof, defs.strip(), body.strip(), sep='\n\n')
    print()


if __name__ == '__main__':
    if len(sys.argv) != 2:
        raise SystemExit('Pass a path to a constantterm/gln checkout')
    main(sys.argv[1])
