"""Read a single action in any multiplication or unsigned division row.

The index holds only the inputs of the column pass. No shift to the left
by a width or row number is needed, even for a negative multiplier.
"""
from dataclasses import dataclass

from check_paired_columns import stamp


def product_bit(w, x, y, i, j):
    """Bit j of the accumulator after consuming i high bits of x.

    The unsigned prefix of a negative w-bit x is (x >> (w-i)) + 2**i.
    For j >= i, divide the low product by 2**i *before* adding y.
    Floor division propagates the borrow from a negative low part.
    """
    low = (x >> (w-i))*y
    if x < 0 and j >= i:
        return (((low >> i)+y) >> (j-i)) & 1
    return (low >> j) & 1


@dataclass(frozen=True)
class Columns:
    div: bool
    w: int
    x: int
    y: int

    @property
    def stride(self):
        # Dispatch, then two or four scans including the failed reads.
        return 1 + (4 if self.div else 2)*(self.w+1)

    @property
    def steps(self):
        return self.stride*self.w + 1

    def word(self, pos):
        if not 0 <= pos < self.steps:
            return None
        w, x, y = self.w, self.x, self.y
        i, offset = divmod(pos, self.stride)
        if i == w:  # failed factor test
            return 5
        prefix = x >> (w-i-1)
        if offset == 0:
            return 6+(prefix & 1)
        scan, col = divmod(offset-1, w+1)
        if col == w:
            # The failed comparison read also pushes one quotient bit.
            return 28+((prefix // y) & 1) if self.div and scan == 0 else 5
        rewind = scan % 2
        j = w-1-col if rewind else col
        b = (y >> j) & 1
        if self.div:
            old = (((prefix >> 1) % y) >> j) & 1
            new = old if scan < 2 else ((prefix % y) >> j) & 1
        else:
            old = product_bit(w, x, y, i, j)
            new = product_bit(w, x, y, i+1, j)
        return stamp(1+b, 1+(new if rewind else old), 3+b, 3+new)
