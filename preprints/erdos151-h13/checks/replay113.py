"""Fresh serial build and transitive axiom audit in a new private directory."""
from hashlib import sha256
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import apply113
import replay112 as build
from replay112 import LEAN, FLAGS, scope104

ROOTS = [*build.ROOTS, 'RamseyMarked113', 'RamseyTrace113', 'RamseyUnmarked113', 'RamseyCompat113',
         'RamseyIncidence113', 'RamseySix113', 'RamseyNine113', 'RamseyStrike113',
         'RamseySelect113', 'RamseyPack113', 'RamseyEnvelope113', 'RamseyExpand113',
         'RamseyCombined113', 'RamseySparse113', 'RamseyCatalog113', 'RamseyPocket113',
         'RamseyFour113']
NAMED = [*build.NAMED, 'MarkSums.four113',
         'Placed112.Placement.incidence', 'Placed112.exclude',
         'MarkSums.local113', 'MarkSums.endpoint132_113',
         'Quiet111.Extension.low_count', 'Quiet111.Extension.missed_edge',
         'Quiet111.Extension.private_bound', 'Quiet111.five', 'Quiet111.select113',
         'Quiet111.impossible113', 'MarkSums.endpoint131_113',
         'Quiet111.six_parity', 'Quiet111.six', 'Quiet111.selectSix113',
         'Quiet111.five_of_six', 'Quiet111.impossibleSix113',
         'Quiet111.Extension.pair_cut', 'Quiet111.Extension.pair_size',
         'Envelope113.removable', 'Envelope113.extend', 'Envelope113.at_cut',
         'MarkSums.placed113', 'MarkSums.fromMarks113', 'MarkSums.strike113',
         'MarkSums.copies113', 'MarkSums.fromCovers113', 'MarkSums.sparse113',
         'Pocket113.gaps', 'Pocket113.through', 'Pocket113.contact',
         'Catalog113.positive', 'Catalog113.negative', 'Catalog113.enclosed',
         'Catalog113.fixed', 'Catalog113.expand',
         'Envelope113.checked', 'Envelope113.listed', 'Envelope113.allowed',
         'Envelope113.copy', 'Envelope113.iff_copy',
         'Pack113.checked', 'Pack113.hit', 'Pack113.impossible',
         'Trace113.size_eq', 'Select113.at66', 'Select113.at76', 'Select113.at41',
         'Strike113.checked', 'Strike113.Drop.no_nine', 'Strike113.Drop.cut', 'Strike113.hit',
         'Trace113.checked', 'Trace113.cost_eq', 'Trace113.low', 'Trace113.high',
         'Quiet111.Extension.nine',
         'Quiet111.Extension.compatible', 'Quiet111.exclude_of_incompatible']


def sources(folder):
    scope104.ROOTS = ROOTS
    result = {}
    for name in scope104.closure(folder):
        path = folder / (name + '.lean')
        result[name] = path if path.exists() else LEAN / path.name
    return result


def prepare(scratch):
    build.prepare(scratch)
    apply113.emit(scratch / 'gen')
    return sources(scratch / 'gen')


def header(files):
    print('Generated sources:', *(n for n,p in files.items() if p.parent != LEAN))
    print('lean', *FLAGS, '-R ROOT -o OBJECT SOURCE')
    print(f'{len(files)} sources with no sorry, sorryAx, admit or native_decide tokens')
    print('source / seconds / peak RSS KiB / exit / SHA-256')


def audit(scratch, binary, files):
    build.NAMED = NAMED
    build.audit(scratch, binary, files)


def main(scratch, deps):
    files = prepare(scratch)
    binary = build.setup(scratch, deps)
    header(files)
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
        raise SystemExit('usage: python3 -IB replay113.py /new/private/scratch /pinned/lean')
    folder = Path(sys.argv[1])
    if not folder.is_absolute() or folder.resolve().is_relative_to(LEAN.parents[2]):
        raise SystemExit('use a new private directory outside the checkout')
    main(folder.resolve(), Path(sys.argv[2]).resolve())
