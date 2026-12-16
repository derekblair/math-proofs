"""Little-endian words and the corresponding Lean lookup functions."""


def bits(mask):
    """Iterate the set bits in increasing order."""
    while mask:
        low = mask & -mask
        yield low.bit_length() - 1
        mask -= low


def mask(items):
    return sum(1 << j for j in items)


def packed(items, width):
    value = 0
    for i, x in enumerate(items):
        assert 0 <= x < (1 << width)
        value |= int(x) << (width * i)
    return value


def word(name, entries, width):
    """A tree of literals, roughly 16 kilobits per leaf."""
    size = max(1, 16384 // width)

    def split(start, end, indent):
        if end == start + 1:
            offset = start * size
            v = packed(entries[offset:offset + size], width)
            if size == 1:
                return hex(v)
            return f"field {hex(v)} {width} (i-{offset})"
        mid = (start + end) // 2
        space = "\n" + "  " * indent
        return (f"if i < {mid * size} then" + space + "  "
                + split(start, mid, indent + 1) + space + "else" + space + "  "
                + split(mid, end, indent + 1))

    n = (len(entries) + size - 1) // size
    return f"def {name} (i : ℕ) : ℕ :=\n  {split(0, n, 1)}\n\n"
