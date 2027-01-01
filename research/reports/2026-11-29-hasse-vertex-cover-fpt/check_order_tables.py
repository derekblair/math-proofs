"""Recover both gap surveys from the serialized ordered words alone.

No factor, dispatch index, native log or expanded scan is required.
Charge each run once, including joins across distinct token types.
"""
from collections import Counter

from check_order_words import mask_word, read, segments, tile_word
from check_paired_columns import add_masks, deposit, split_row
from check_scan_interiors import append
from check_word_runs import Runs, changes, literal, split_changes


def masks(row, hist):
    div, w, y, i, n, bit, shifted, old, new = row
    assert 0 < i <= i+n-1 < w-1
    bins = [0]*8
    if shifted:
        assert not div
        # For a stationary negative prefix the two sign runs grow
        # and shrink by one each row. Sum the arithmetic progression
        # from its endpoints, independently of the split in _moving.
        last = i+n-1
        if n > 1:
            assert old == new == -y and min(i, w-last) >= y.bit_length()+2
        for j in (i, last):
            split_row(bins, w, j, y, old, new)
        assert all((b*n) % 2 == 0 for b in bins)
        bins = [b*n//2 for b in bins]
        diff = split_changes(w, i, y, old, new)
        assert diff == split_changes(w, last, y, old, new)
    else:
        add_masks(bins, w, y, old, new, n)
        diff = changes(w, y, old, new)
        if div:
            assert 0 <= old <= new < y
            add_masks(bins, w, y, old, old, n)
            diff += changes(w, y, old, old)
            hist[28] += n
    assert min(bins) >= 0 and sum(bins) == n*w*(1+div)
    deposit(hist, bins)
    hist[6+bit] += n
    hist[5] += n*(2+div)
    # Each dispatch, nonempty scan and failed read starts a run.
    return Runs(1+(2+2*div)*(w+1), 5+4*div+diff, 6+bit, 5).repeat(n)


def decode(body):
    hist, total = Counter(), Runs()
    for size, data, get in segments(body):
        if get is mask_word:
            block = masks(data, hist)
        elif get is tile_word:
            stride, bands = data
            n = size//stride
            for z, a, d in bands:
                hist[z] += n*a + d*(n*(n-1)//2)
            row = literal([z for z, _, _ in bands])
            block = Runs(stride, row.count, row.first, row.last).repeat(n)
        else:
            z, w = data
            if z == w:
                hist[z] += size
                block = Runs(size, 1, z, z)
            else:
                hist[z] += size//2
                hist[w] += size//2
                block = Runs(size, size, z, w)
        assert size == block.steps and (block.first, block.last) == (get(data, 0), get(data, size-1))
        total += block
    assert total.steps == hist.total() > 0 and min(hist.values()) > 0
    assert len(hist) <= total.count <= total.steps
    return hist, total


def interior(body):
    """Read clipped scans in order. No repeated or sloping rows occur."""
    runs = []
    for size, data, get in segments(body):
        assert get is tile_word
        stride, bands = data
        assert size == stride
        for z, length, slope in bands:
            assert not slope
            append(runs, z, length)
    return tuple(runs)


def check_run_ends(body, length, runs):
    """Read both ends of each expected run and miss just past the last."""
    offsets, words = [], []
    pos, prev = 0, None
    for z, n in runs:
        assert z != prev and n > 0
        offsets.extend((pos, pos+n-1))
        words.extend((z, z))
        pos += n
        prev = z
    assert pos == length > 0
    assert read(body, length, offsets+[length]) == words+[None]
