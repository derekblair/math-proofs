import hashlib
import os
from pathlib import Path
import sys
import tempfile

root = Path('..').resolve()
cwd = Path.cwd()
def sha(b): return hashlib.sha256(b).hexdigest()
def assemble_pinned(package, digest):
    # Read only the Python assembly block, not the surrounding shell or Lean invocation.
    loc = root / package
    py = loc.joinpath('replay.sh').read_text().split(" <<'PY'\n", 1)[1].split('\nPY\n', 1)[0]
    previous_argv = sys.argv
    with tempfile.TemporaryDirectory() as tmp:
        dst = Path(tmp, 'assembled.lean')
        try:
            os.chdir(loc)
            sys.argv = ['assemble-pinned', str(dst)]
            exec(compile(py, package + '/replay.sh#assembly', 'exec'), {'__name__': '__main__'})
        finally:
            os.chdir(cwd)
            sys.argv = previous_argv
        result = dst.read_bytes()
    assert sha(result) == digest, (package, sha(result))
    return result

w = assemble_pinned('eg-cubic-boundary-lists','32f08823d17617246f5a3a6059416f240c633d928b568dae21303885df304ee3')
af = assemble_pinned('eg-girth-five-ordered-clean-flower','8c717554c1be2a8c2b214a0d5279afa5273b330a14ec09fb502c643116c55043')
b = assemble_pinned('eg-signed-cubic-rotation','31b183ef33ebadaf7efcd695cab21a03a4af2bbf391914c1a624a98d68355d82')
a = b'import Mathlib.Data.Fin.VecNotation\n' + af + b'\n' + Path('RawCleanFlowerBlock.lean').read_bytes() + Path('HexParityAndWeightBlock.lean').read_bytes()
assert sha(a) == '7327e2d1af94b346767d0e3bb7b5694dfe13573b91cf89ed04714d75bcd90c4f', sha(a)
assert a.count(w) == b.count(w) == 1
ap, at = a.split(w)
bp, bt = b.split(w)
result = (b'import Mathlib.Algebra.BigOperators.Fin\n' + bp + ap + w + at + b'\n' +
    Path('GirthFiveBoundaryAndAllShortPairs.lean').read_bytes() + b'\n' + bt +
    b'\n' + Path('SignedGirthFiveEndpoint.lean').read_bytes())
digest = '94e64905d64bfd08fbca3038fb2c8ddd73fa97c98d0f137f7c337348417aad6f'
assert sha(result) == digest, sha(result)
Path(sys.argv[1]).write_bytes(result)
print('verified exact SHA256',digest)
