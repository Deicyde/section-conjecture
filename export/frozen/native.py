#!/usr/bin/env python3
"""Share AnabLab's original declarations with the gln comparison.

Run from the AnabLab checkout, with a trusted isolate directory produced by
verify_direct.py. The optional gln argument requires the full solution build.
"""
import argparse
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
REV = '9924a353b78b2920c20fdf585ae0e302d6206451'
MOD = "AnabelianGeometry/SectionConjecture/Statement/Main.olean"


def once(text, old, new):
    if text.count(old) != 1:
        raise ValueError(f"Unexpected source near {old}")
    return text.replace(old, new)


def stage(out):
    # Keep the original checker's closure, inverse translation and replay.
    # Only the target module, import list and qualification policy change.
    pack = (ROOT / 'PackComparison.lean').read_text()
    pack = once(pack, 'let shared : Array Import := #[{module := common}]',
                'let shared : Array Import := #[{module := common},\n'
                '      {module := `SectionConjecture.Inputs.OpenAI}]')
    pack = once(pack, ' || (`SectionConjecture).isPrefixOf n', '')
    pack = once(pack, '`GlnTransport [`GlnComparison.direct_of_fieldForm,',
                '`SharedTransport [`GlnComparison.direct_of_fieldForm,')
    packed = once((ROOT / 'PackedCheck.lean').read_text(), 'import GlnTransport\n',
                  'import SharedTransport\nimport SharedConsumer\n')
    packed += ('\n#check fun h : SectionsAndComplements.FunctionField₂.FieldForm =>\n'
               '  GlnShared.restore (GlnComparison.portable_global h)\n')
    cut = once((ROOT / 'GlnCut.lean').read_text(), 'import PackedCheck\n',
               'import SharedPackedCheck\n')
    for name, text in [('PackShared', pack), ('SharedPackedCheck', packed), ('SharedCut', cut)]:
        (out / (name + '.lean')).write_text(text)
    for name in ['SharedConsumer.lean', 'CheckShared.lean', 'SharedSection.lean']:
        shutil.copyfile(HERE / name, out / name)


def check(text, name):
    reports = re.findall(re.escape("'" + name + "'") +
                         r"(?:\s+depends on axioms:\s*\[([^\]]*)\]|\s+does not depend on any axioms)", text)
    if len(reports) != 1:
        raise ValueError(f"Missing or repeated axiom report for {name}")
    extra = {v.strip() for v in reports[0].split(',') if v.strip()} - {
        'propext', 'Classical.choice', 'Quot.sound'}
    if extra:
        raise ValueError(f"Unexpected axioms of {name}: {extra}")


def main(modules, solution):
    chain = Path('lean-toolchain').read_text().strip()
    if chain != 'leanprover/lean4:v4.34.1':
        raise ValueError('Expected the AnabLab Lean 4.34.1 checkout')
    lock = Path('scripts/interfaces.lock').resolve(strict=True)
    modules = modules.resolve(strict=True)
    if not (modules / 'AnabTransport.olean').is_file():
        raise FileNotFoundError(modules / 'AnabTransport.olean')
    env = os.environ.copy()
    env.update(ELAN_TOOLCHAIN=chain, LEAN_NUM_THREADS='1')
    paths = env.get('LEAN_PATH') or subprocess.check_output(
        ['lake', 'env', 'printenv', 'LEAN_PATH'], text=True, env=env).strip()
    libs = [str(Path(p).resolve()) for p in paths.split(os.pathsep) if p]
    libs.insert(0, str(modules))
    if solution:
        solution = solution.resolve(strict=True)
        sha = subprocess.check_output(['git', '-C', solution, 'rev-parse', 'HEAD'],
                                      text=True).strip()
        if sha != REV:
            raise ValueError('Unexpected revision of gln')
        lib = solution / '.lake/build/lib/lean'
        if not (lib / MOD).is_file():
            raise FileNotFoundError(lib / MOD)
        libs.insert(0, str(lib))

    with tempfile.TemporaryDirectory() as work:
        stage(Path(work))
        env['LEAN_PATH'] = os.pathsep.join([work, *libs])

        def run(*args):
            proc = subprocess.run(['lean', '-j1', *args], cwd=work, env=env,
                                  text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            print(proc.stdout, end='', flush=True)
            proc.check_returncode()
            return proc.stdout

        def build(name, *targets):
            log = run('-o', name + '.olean', name + '.lean')
            for target in targets:
                check(log, target)

        build('SharedConsumer', 'GlnShared.restore')
        pack = run('--run', 'PackShared.lean')
        for name in ['direct_of_fieldForm', 'direct_of_goodReductionForm']:
            if pack.count('Checked identical theorem type for GlnComparison.' + name) != 1:
                raise ValueError(f'No replay result for {name}')
        build('SharedPackedCheck', 'GlnComparison.portable_global', 'GlnComparison.portable_local')
        if solution:
            build('SharedCut', 'GlnComparison.ofLocalToGlobal', 'GlnComparison.sectionConjectureFor')
            build('SharedSection', 'SectionConjecture.section_conjecture')
        run('--run', 'CheckShared.lean', 'solution' if solution else 'ready', lock)


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('modules', type=Path)
    cli.add_argument('--solution', type=Path, help='checkout with a trusted compiled gln solution')
    args = cli.parse_args()
    main(args.modules, args.solution)
