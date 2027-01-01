"""Generate the proof in a new directory and check its full import closure serially."""
from contextlib import redirect_stdout
from hashlib import sha256
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import apply115
import joins115
import misses115
import replay114 as prior
from replay114 import build, LEAN, scope104

ROOTS = ['RamseyFour115']
NAMED = [
    *prior.NAMED,
    *('Roots115.' + n for n in [
        'drop_mass', 'essential', 'two_rows', 'one_row', 'touched', 'critical131',
        'copy131', 'copy132', 'minimum', 'exact_credit']),
    *('Catalog115.' + n for n in [
        'maximal_row', 'pack_of_maximal', 'numbered', 'sound', 'transfer', 'checked', 'cover',
        'highChecked', 'reached', 'absent_le', 'transfer69', 'cover69', 'both']),
    *('Pocket115.' + n for n in [
        'four', 'twoOwners', 'balance', 'floor', 'contact', 'of_outside', 'support',
        'iff_outside', 'cover']),
    *('Join115.' + n for n in ['exclude', 'relabel', 'resolve', 'rejects', 'accepted', 'through']),
    *('Misses115.' + n for n in ['seek_mem', 'lower', 'fails', 'checked']),
    *('Forward115.' + n for n in ['local69', 'unresolved', 'first', 'second', 'contact']),
    'MarkSums.at131_115', 'MarkSums.at132_115', 'MarkSums.four115', 'MarkSums.unified115',
]


def prepare(scratch):
    prior.prepare(scratch)
    folder = scratch / 'gen'
    raw = scratch / 'raw'
    raw.mkdir()
    with redirect_stdout(sys.stderr):
        joins115.generate(raw)
        joins115.emit(folder, raw)
        misses115.emit(folder)
    apply115.emit(folder)
    scope104.ROOTS = ROOTS
    files = {}
    for name in scope104.closure(folder):
        path = folder / (name + '.lean')
        files[name] = path if path.exists() else LEAN / path.name
    return files


def audit(scratch, binary, files):
    build.NAMED = NAMED
    build.audit(scratch, binary, files)


def main(scratch, deps):
    files = prepare(scratch)
    binary = build.setup(scratch, deps)
    prior.prior.header(files)
    output = scratch / 'olean/MathProofs/Erdos151'
    output.mkdir(parents=True)
    for name, src in files.items():
        root = LEAN.parents[1] if src.parent == LEAN else src.parent
        stats = build.run(binary, ['-R', root, '-o', output / (name + '.olean'), src],
                          scratch / 'logs' / (name + '.log'))
        print(src.name, *stats, sha256(src.read_bytes()).hexdigest(), flush=True)
    audit(scratch, binary, files)


if __name__ == '__main__':
    if not __debug__ or len(sys.argv) != 3:
        raise SystemExit('usage: python3 -IB replay115.py /new/private/scratch /pinned/lean')
    folder = Path(sys.argv[1])
    if not folder.is_absolute() or folder.resolve().is_relative_to(LEAN.parents[2]):
        raise SystemExit('use a new private directory outside the checkout')
    main(folder.resolve(), Path(sys.argv[2]).resolve())
