"""Exercise the matcher with renumbered and deliberately changed terms."""
from contextlib import redirect_stdout
import io
import json
from pathlib import Path
import subprocess
import tempfile
import sys

import compare

HEADER = {"meta":{"format":{"version":"3.1.0"},"lean":{"version":"test","githash":"test"}}}

def sample(shift, error=''):
    yield HEADER
    if shift:
        yield {"in":1, "num":{"pre":0, "i":123}}
        yield {"il":1, "succ":0}
        yield {"ie":0, "sort":1}
    yield {"in":1+shift, "str":{"pre":0,"str":"Test"}}
    yield {"in":2+shift, "str":{"pre":1+shift if error != 'scope' else 0,"str":"T"}}
    yield {"il":1+shift, "param":2+shift}
    yield {"ie":shift, "sort":1+shift if error != 'level' else 0}
    yield {"ie":1+shift, "bvar":0 if error != 'binder' else 1}
    yield {"ie":2+shift, "lam":{"name":shift,"type":shift,"body":1+shift,"binderInfo":"default"}}
    yield {"ie":3+shift, "forallE":{"name":shift,"type":shift,"body":shift,"binderInfo":"default"}}
    yield {"def":{"name":2+shift, "all":[2+shift], "type":3+shift if error != 'type' else shift,
                  "value":2+shift if error != 'body' else shift, "levelParams":[2+shift]}}
    yield {"ie":4+shift, "const":{"name":2+shift,"us":[1+shift]}}
    yield {"ie":5+shift, "app":{"fn":4+shift,"arg":shift}}
    yield {"thm":{"name":1+shift,"type":5+shift if error != 'signature' else shift,
                  "value":shift,"levelParams":[2+shift]}}

def blob(shift, error=''):
    return b''.join(json.dumps(x, separators=(',', ':')).encode()+b'\n' for x in sample(shift, error))

def main(exe):
    with tempfile.TemporaryDirectory() as tmp:
        ref, matches = Path(tmp)/'ref', Path(tmp)/'matches'
        ref.write_bytes(blob(0))
        for error in ('', 'scope', 'level', 'binder', 'type', 'body', 'signature'):
            result = subprocess.run([exe, ref], input=blob(1, error),
                                    capture_output=True, check=True)
            matches.write_bytes(result.stdout)
            try:
                with redirect_stdout(io.StringIO()):
                    compare.compare(ref, matches)
            except ValueError:
                if not error:
                    raise
                print('Rejected changed', error)
            else:
                if error:
                    raise ValueError('missed '+error)
                print('Accepted renumbered syntax')

if __name__ == '__main__':
    main(sys.argv[1])
