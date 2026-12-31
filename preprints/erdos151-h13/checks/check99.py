"""Audit the unrestricted 25/67 run and both high-branch replays."""
from collections import defaultdict
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from cover94 import targets
from floor_extensions import canonical_order, independent_sets, valid
from full94 import digest, ledger
from peel98 import graph
from positive97 import numbering, verify
from seven66 import avoiding, maximal, pack
from tail99 import reverse as recover


def passes(tables, accepted):
    reported = defaultdict(set)
    for line in accepted.read_text().splitlines():
        i, *rows = map(int, line.split())
        assert len(rows) == 8 and rows == sorted(rows) and tuple(rows) not in reported[i]
        reported[i].add(tuple(rows))
    layouts = {tuple(graph(i)): i for i in range(5)}
    models = targets()
    found = set()
    with tables.open() as f:
        for i, line in enumerate(f):
            if i not in reported:
                continue
            g = tuple(map(int, line.split()))
            assert len(g) == 25 and valid(g, 7, 67)
            key, _ = canonical_order(g)
            index = layouts[key]
            assert index not in found
            found.add(index)
            sets = independent_sets(g, 7)
            masks = sorted(m for group in sets for m in group if maximal(g, m))
            tags = list(avoiding(masks, sets[7], 25))
            assert all(tags)
            good = set()
            bad = 0
            for group in pack(tags, 8):
                rows = tuple(masks[j] for j in group)
                fixed, witness = verify(rows, sets)
                if witness is not None:
                    bad += 1
                    continue
                assert sum(x.bit_count() for x in fixed) == (54 if index == 0 else 55)
                assert len(numbering(g, fixed, models)) == 34
                good.add(rows)
            assert good == reported.pop(i) and len(good) == (4 if index == 0 else 1)
            assert bad == int(index == 2)
            print('table', i, 'layout', index, 'rows', len(masks),
                  'passing', len(good), 'rejected', bad)
    assert not reported and found == set(range(5))


def progress(folder, prefix, expected):
    free = len(expected) == 6
    path = folder / (prefix + ('.progress' if free else '.cnt'))
    result = folder / (prefix + ('.free' if free else '.out'))
    history = [tuple(map(int, line.split())) for line in path.read_text().splitlines()]
    assert history[-1] == expected
    assert [r[0] for r in history] == list(range(4096, expected[0], 4096)) + [expected[0]]
    assert all(all(a <= b for a, b in zip(x, y, strict=True))
               for x, y in zip(history, history[1:]))
    assert len(result.read_bytes().splitlines()) == expected[3]
    print(prefix, 'unrestricted' if free else 'budgeted', *expected)


def run(d):
    ledger(d/'67.in', d/'67.counts', d/'67.g')
    for name, checksum in {
        '67.free': 'ab6ecc9df399936daa995aa2b034009b1034aef95ad7e7996f7a3edccb8537a2',
        '67.progress': '933cee5fa09f981a31feb594dddf131ccde62fc3798df003eb3d57e50cef1d83',
        '67.reverse': 'ba1fc60cbac13a5ffabb64bc40077a090d8f5743efc995380ba2ffe822314830',
        'all18.trace': '31ee545b49cfead7a0fca2cf995ba92d15d69bb0ada4c33e0563fcaf702ec9dc',
        'all18.nines': 'e09994dd6414a8784647fdd78b401593c25122cd6354aa6a6113530ecbb7bf43',
        'all18.g': '438ca7a66b879329d9c75154ae55d678cc4d87e4766ba896f3bea418c9f7c4b8',
        'all18.cnt': '7b0818a95f76b2960f2f59e01ef90071a2bfc6cad88389396174426f3464ad64',
        'all18.progress': '769daf8227caaaa999387be41bd3c07dcbf18458ccd1eb8afe0c73080217591a',
        'all18.reverse': 'de23c719a1f6c2d84fd1f563755952765112de08cc72df8b10e97fd94a7bbe1c',
        '1939.progress': '6dc24b25a0d962c80243c78ca233dce38b1582cf458e023f6293e03d796bbd80',
        '1939-pre.g': '33786e32e234106af5de434f2e7bf5b326901fb45993902e66cf7d0973f60f0d',
        '1834-pre.g': 'fc48285ce5e86fa053266f99ff65a2f18068182f99857fd6f0386436508287c7',
        'combined.g': '5463bb42725a5f2800610c5a0fd20d2ac2b7e38d3f3eec90f64b2be2d345c6bb',
        'extreme.g': '354cafb1807f05554c49b4031ff0a81f07cdad352262b8aaa25e2d3dea671643',
        '1939.g': '0a25a9dcc03b17a9a3646b543ce488d8d442ccb8966b0793038bacb55fc1e4ca',
        '1939-pre.filtered': 'c95de82865ec0c6926dc6289f8386406aa458ea749aaa1775b026bf9366d94ff',
        '1939.rest': '2772d4f4ff3d3381c9ef844c01be7d344839d2adbdd7df16a521c0cae41784a1',
        '1939.reverse': 'bf0a7672b9cb6b488353ed3b2d79e52f6afb1a99a81d06ce64906053eeed7777',
        '1834-pre.filtered': '30e02bf1f1ce84ec25e00f4c288de9ea3d5961ab5145134ff98cb61008a0f26b',
        '1834.g': '660d413b77206036b323382e67291ca5b30c4fa4a0366f80e2114f1c34a1c422',
        'both.g': 'cbdcbf96817713c3a486791035767602fe9cc38e39c7711193e0ab0cf8f8b467',
    }.items():
        assert digest(d/name) == checksum, name
    for q in (18, 19):
        branch = '1834' if q == 18 else '1939'
        assert digest(d/f'h{q}/0.g') == digest(d/(branch+'-pre.filtered'))
    # Compare branch counts, not just the sum. Tied roots can occur across branches.
    stages = [line.split() for line in (d/'67.counts').read_text().splitlines()
              if line.startswith('25 ') and 'total' not in line]
    reverse = (d/'67.reverse').read_text().splitlines()
    for forward, back in zip(stages, reverse[:-1], strict=True):
        _, q, e, count, _, lists, tables = forward
        fields = back.split()
        assert fields[1::2] == ['inputs', 'used', 'roots', 'lists', 'tables']
        assert [fields[j] for j in (0, 2, 8, 10)] == [q+'/'+e, count, lists, tables]
        assert 0 < int(fields[4]) <= int(count) and int(fields[6]) >= int(tables)
    assert reverse[-1] == 'tables 613285 tied 343715 lists 1781901'
    progress(d, '67', (613285, 2625, 19213570, 8, 370518502, 2634))
    passes(d/'67.g', d/'67.free')
    assert (d/'1939.log').read_text().splitlines()[-1] == (
        'complete inputs 10447 spoke checks 18462725 assigned 2445667 outputs 2054532 '
        'distinct 1097404 overlap 957128')
    assert (d/'1939.reverse').read_text().splitlines()[-1] == 'tables 1097404 tied 692573 lists 2445667'
    progress(d, '1939-pre', (202503, 1306, 61449, 0))
    progress(d, '1939', (894901, 969, 395480, 0))
    progress(d, '1939', (1097404, 3573, 132275837, 0, 593011457, 3638))
    progress(d, '1834', (36008, 6, 56, 0))
    progress(d, 'both', (40812, 6, 56, 0))
    progress(d, 'both', (40812, 33, 45006, 0, 21661181, 33))
    assert (d/'both.reverse').read_text().splitlines()[1] == (
        'prefix 39514 leaf 35189 both 19111 covered 40812')

    progress(d, 'extreme', (90516, 6, 61, 0))
    progress(d, 'extreme', (90516, 21, 8832, 0, 48160692, 26))
    assert (d/'combined.log').read_text().splitlines() == [
        'prefix, leaf, three twos, two sixes 2048 62 1511 1025 covered 4573 remaining 156000',
        'extreme 3865304 142478 90516 shared tables 14524 union 116804']
    assert (d/'combined.reverse').read_text().splitlines() == [
        '18/34 inputs 160573 used 45595 roots 612910 lists 673479 tables 116804',
        'prefix 39514 leaf 35189 both 19111 covered 116804',
        'extreme 142478 common 4 checked 198066',
        '19/40 inputs 172534 used 71082 roots 645969 lists 657976 tables 116795',
        'tables 116804 tied 116804 lists 1331455']
    assert (d/'combined.score').read_text().splitlines()[1:3] == [
        'degree mask 64 tables 9', 'degree mask 96 tables 116795']
    assert (d/'1939.score').read_text().splitlines()[1] == 'degree mask 32 tables 1097404'
    print('first selection of 18/34 inputs 4573 of 160573, lists', 39514+35189-19111+142478-4,
          'tables 116804')

    assert (d/'all18.log').read_text().splitlines() == [
        'remaining 156000 row tests 10778275 assigned 1220776 range outputs 1124752',
        'complete inputs 160573 assigned 1418842 tables 279649 overlap 961907']
    assert (d/'all18.score').read_text().splitlines() == [
        'order edges tables minimum unique-root 18 34 279649 80 0',
        'degree mask 64 tables 47', 'degree mask 96 tables 279602',
        'minimum low 5 surplus 0 26']
    recover(d)
    assert (d/'all18.nines').read_bytes() == Path(__file__).with_name('nines99.txt').read_bytes()
    assert not (d/'all18.plain').read_bytes()
    progress(d, 'all18', (279649, 15, 124, 0))
    progress(d, 'all18', (279649, 55, 70408, 0, 146771620, 64))


if __name__ == '__main__':
    if not __debug__ or len(sys.argv) != 2:
        raise SystemExit('use check99.py scratch')
    run(Path(sys.argv[1]))
