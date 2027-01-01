"""Rebuild the isolated joint proof and audit its entire import closure."""
from hashlib import sha256
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import apply114
import floors114
import replay113 as prior
import trees114
import weights114
from replay113 import build, LEAN, scope104

ROOTS = ['RamseyFour114']
NAMED = [
    'MarkSums.four113', 'Pocket113.contact', 'Catalog113.expand', 'MarkSums.sparse113',
    'MarkSums.fromCovers113', 'MarkSums.endpoint132_113', 'Placed112.Placement.incidence',
    'Select113.at66', 'Select113.at76', 'six_floors_of_extensions', 'tight_six_floors',
    'FloorCascade.seven_bound', 'FloorCascade.eight_bound', 'FloorCascade.nine_bound',
    *('ActiveCuts.RowMasks.CutSearch.' + n for n in [
        'layout14', 'layout15', 'complete', 'Weight97.empty', 'priced114', 'valid14', 'lower14',
        'valid15', 'lower15', 'empty19', 'empty20a', 'empty20b', 'empty21',
        'exclude_cut', 'no19', 'no20a', 'no20b', 'no21']),
    *('PriceTree114.' + n for n in [
        'seek_mem', 'Valid.take', 'valid_walk', 'cheaper', 'Tree.lower', 'checked',
        'allPocket', 'prices', 'contact', 'allSpecial']),
    'Blanks114.count', 'Blanks114.exclude', 'Blanks114.pair_test', 'Blanks114.octet_test',
    'Special114.impossible', 'Special114.no68', 'Special114.four69',
    'Roots114.twelve', 'Roots114.copy_of_fewer', 'Roots114.checked',
    'MarkSums.blocked114', 'MarkSums.placed114', 'MarkSums.original114', 'MarkSums.four114',
    'MarkSums.at131_114', 'MarkSums.at132_114', 'MarkSums.four69_114',
]


def prepare(scratch):
    prior.prepare(scratch)
    folder = scratch / 'gen'
    for part in [floors114, weights114, trees114, apply114]:
        part.emit(folder)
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
    prior.header(files)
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
        raise SystemExit('usage: python3 -IB replay114.py /new/private/scratch /pinned/lean')
    folder = Path(sys.argv[1])
    if not folder.is_absolute() or folder.resolve().is_relative_to(LEAN.parents[2]):
        raise SystemExit('use a new private directory outside the checkout')
    main(folder.resolve(), Path(sys.argv[2]).resolve())
