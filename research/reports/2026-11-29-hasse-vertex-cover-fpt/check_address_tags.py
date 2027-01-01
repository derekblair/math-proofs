"""Count and select by addressed column operations, including both directions.

The paired predictions use the actual wiring recorded by the program
parser and the dispatch positions in the positional index. The isolated
checks instead decode the actions in every saved affine band.
"""
from collections import Counter
from itertools import groupby

from check_affine import START, W, column, counts, expand, seed
from check_affine_focus import literal, ticks
from check_band_states import index
from check_column_index import Columns
from check_paired_index import paired_index


SAMPLE = ("b", "c", "e", "f")
LAGRANGE = ("rhs", "aout", "saved", "result")


def classify(div, pc, src):
    _, reads, writes = column(div, pc, src)
    keys = reads + tuple(k for k, _ in writes)
    if keys not in ((1, 2, 3, 4), (3, 4, 1, 2)):
        return 0
    a, b = reads
    if writes[0][1] != src[a][0][0] or (a == 3 and writes[1][1] != src[b][0][0]):
        return 5
    return 1 if a == 1 else 2


def recode(c):
    _, families = index(c)
    return [(n, [(classify(c.div, pc, src), a, d)
                 for (_, a, d), (pc, src) in zip(bs, states, strict=True)])
            for n, bs, states in families]


def pick(tiles, tag, rank, base=0):
    """Bisect by matching area. Return the absolute zero-based position."""
    for n, bands in tiles:
        kept = [b for b in bands if b[0] == tag]
        m = ticks(n, kept)
        if rank >= m:
            base += ticks(n, bands)
            rank -= m
            continue
        lo, hi = 0, n
        while lo+1 < hi:
            mid = (lo+hi)//2
            if rank < ticks(mid, kept):
                hi = mid
            else:
                lo = mid
        rank -= ticks(lo, kept)
        base += ticks(lo, bands)
        for z, a, d in bands:
            length = a+lo*d
            if z == tag:
                if rank < length:
                    return base+rank
                rank -= length
            base += length
        raise AssertionError("missing occurrence within selected row")
    return None


def requests(w, hist, groups):
    for tag in range(1, groups+1):
        n = hist[tag]
        for j in (n-1, n//2+w//3, 0, n, 0):
            yield tag, j
    yield 5, 0


def clock(passes, tag, rank):
    """Independent row arithmetic, with the failed reads left unselected."""
    for start, c, key in passes:
        if tag not in (key, key+1):
            continue
        per_row = c.w*(1+c.div)
        row, k = divmod(rank, per_row)
        if row < c.w:
            pair, col = divmod(k, c.w)
            return start + row*c.stride + 1 + (2*pair+tag-key)*(c.w+1) + col
        rank -= c.w*per_row
    return None


def receipt(label, steps, passes, groups, tiles=None):
    hist = Counter()
    for _, c, tag in passes:
        assert c.w == W
        hist[tag] += c.w**2*(1+c.div)
        hist[tag+1] += c.w**2*(1+c.div)
    # Every scan is preceded and followed by at least one untagged step.
    runs = 1+2*(sum(hist.values())//W)
    hist[0] = steps-sum(hist.values())
    assert hist[0] > 0
    if tiles is not None:
        assert counts(tiles) == hist
        last, actual = None, 0
        for n, bs in tiles:
            tags = [z for z, _ in groupby(b[0] for b in bs)]
            actual += n*len(tags)-(n-1)*(tags[0] == tags[-1])-(last == tags[0])
            last = tags[-1]
        assert actual == runs
    answers = []
    for tag, rank in requests(W, hist, groups):
        pos = clock(passes, tag, rank)
        if tiles is not None:
            assert pick(tiles, tag, rank) == pos
        if pos is not None:
            assert 0 <= pos < steps
        answers.append(0 if pos is None else pos+1)
    totals = ",".join(str(hist[z]) for z in range(6))
    return f"{label} steps {steps} runs {runs} counts {totals} picks {','.join(map(str, answers))}."


def predictions(full):
    if not __debug__:
        raise RuntimeError("enable assertions")
    for div, x, y in ((False, -1, 1), (False, -3, -5), (False, 49, -48), (True, 1, 1)):
        c = Columns(div, W, x, y)
        yield receipt(f"ColumnSurvey {'div' if div else 'mul'} {x} {y}", c.steps,
                      [(0, c, 1)], 2, recode(c))
    if full:
        trace = paired_index(True)
        passes = [(start, c, {SAMPLE: 1, LAGRANGE: 3}[trace.column_keys[start]])
                  for start, c in trace.column_passes()]
        assert len(passes) == len(trace.column_keys)
        assert Counter((tag, c.div) for _, c, tag in passes) == {
            (1, True): 49, (3, False): 4949, (3, True): 1}
        yield receipt("PairedSurvey n 0", trace.steps, passes, 4)


def dense_check():
    cases = steps = queries = 0
    for w in (2, 3, 4, 34, 80, 127):
        if w < 5:
            examples = ((div, x, y) for div in (False, True) for x in range(1 << w)
                        for y in (range(1, 1 << (w-1)) if div else range(1 << w)))
        else:
            examples = [(False, -1, 1), (False, -3, -5), (False, 49, -48), (True, 1, 1)]
        for div, x, y in examples:
            c = Columns(div, w, x, y)
            tiles = recode(c)
            pc, s = START, seed(x, y, w)
            tags = []
            for _, dest, dst in literal(div, pc, s, c.steps):
                tags.append(classify(div, pc, s))
                pc, s = dest, dst
            assert pc is None and tags == expand(tiles) and len(tags) == c.steps
            assert counts(tiles) == Counter(tags)
            for tag in (0, 1, 2, 5):
                positions = [j for j, v in enumerate(tags) if v == tag]
                ranks = range(len(positions)+1) if w < 5 else {0, len(positions)//2,
                                                             max(0, len(positions)-1), len(positions)}
                for rank in ranks:
                    pos = positions[rank] if rank < len(positions) else None
                    assert pick(tiles, tag, rank, 91) == (None if pos is None else pos+91)
                    if tag:
                        assert clock([(0, c, 1)], tag, rank) == pos
                    queries += 1
            steps += c.steps
            cases += 1
    return cases, steps, queries


if __name__ == "__main__":
    print("Cases, positions and selections", dense_check(), flush=True)
    for line in predictions(True):
        print(line, flush=True)
