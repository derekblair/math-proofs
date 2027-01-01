"""Verify the complete restricted run from 17-vertex inputs.

Pass the input, restoration log, numbered tables, accepted rows, spoke
counts and the independent signature search output in that order.
"""
from hashlib import sha256
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from window95 import empty17


def check(seeds, log, tables, rows, progress, maxima):
    empty17()
    assert sha256(seeds.read_bytes()).hexdigest() == '9db3559256fa14b4edbf1e2fa16afa19b1c46c8aebd4655b3079523fbed22f3d'
    assert sha256(log.read_bytes()).hexdigest() == '55bb4debb9626ead3ce1b14d178e0514cca3d74d673533c5c3b5bcfed2be1832'
    assert seeds.read_text().splitlines()[-4:] == [
        '25 68 6 10 3', '17 24 -1', '17 25 -1', '17 26 -1']
    assert log.read_text().splitlines()[-4:] == [
        '25 17 24 0 0 0 0', '25 17 25 2 48864 16112 1994',
        '25 17 26 30 2398839 6796 511', '25 total 2505']
    data = tables.read_bytes()
    assert sha256(data).hexdigest() == '149a2de23ac40c3e9bf34e2582c45f068229d38895a8725aa97e80807dbd2eac'
    graphs = [tuple(map(int, line.split())) for line in data.splitlines()]
    assert graphs == sorted(set(graphs)) and len(graphs) == 1994+511
    assert all(len(g) == 25 and sum(v.bit_count() for v in g) == 136 for g in graphs)
    assert progress.read_text().split() == ['2505', '0', '0', '0']
    assert not rows.read_bytes()
    assert maxima.read_text().splitlines() == [
        'packing bound 5 tables 1494', 'packing bound 6 tables 979',
        'packing bound 7 tables 32']
    assert 1494+979+32 == len(graphs)
    print('three branches, tables, possible extensions', len(graphs), 0)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    check(*map(Path, sys.argv[1:]))
