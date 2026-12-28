"""Check proposed arithmetic tiles from fresh stacks, without a row search.

Only the tests use the producer. The reader obtains the next instruction
from column and validates every supplied band on its own six tapes.
"""
from check_affine import START, W, at, column, expand, packed, run, seed


def require(ok):
    if not ok:
        raise ValueError("invalid arithmetic tile")


def check_row(div, src, bands, m):
    """Check rows 0 through m simultaneously. A read must consume its
    whole leading block everywhere or leave a positive remainder everywhere.
    """
    pc = START
    tapes = list(src)
    for i, (word, a, d) in enumerate(bands):
        require(pc is not None and (i == 0 or pc != START))
        require(min(a, a+m*d) > 0)
        dest, reads, writes = column(div, pc, tapes)
        if (a, d) != (1, 0):
            keys = [*reads, *(k for k, _ in writes)]
            require(dest == pc and len(keys) == len(set(keys)))
        code = 1
        for k in reads:
            code *= 5
            if tapes[k]:
                bit, u, v = tapes[k][0]
                code += bit+1
                u, v = u-a, v-d
                if (u, v) == (0, 0):
                    tapes[k] = tapes[k][1:]
                else:
                    require(min(u, u+m*v) > 0)
                    tapes[k] = ((bit, u, v),) + tapes[k][1:]
        for k, bit in writes:
            code = 5*code + 3+bit
            if tapes[k] and tapes[k][0][0] == bit:
                _, u, v = tapes[k][0]
                tapes[k] = ((bit, u+a, v+d),) + tapes[k][1:]
            else:
                tapes[k] = ((bit, a, d),) + tapes[k]
        require(word == code)
        pc = dest
    require(bands and pc in (START, None))
    return pc, tuple(tapes)


def guided(div, w, x, y, tiles):
    """Return the final file and time only for a complete accepted stream."""
    try:
        pc, s, ticks = START, seed(x, y, w), 0
        for n, bs in tiles:
            require(pc == START and n > 0)
            if n == 1:
                require(all(d == 0 for _, _, d in bs))
                pc, s = check_row(div, s, bs, 0)
            else:
                pc, first = check_row(div, s, [(z, a, 0) for z, a, _ in bs], 0)
                require(pc == START)
                line = tuple(tuple((b, a, u-a) for (b, a, _), (_, u, _) in
                                   zip(src, dst, strict=True))
                             for src, dst in zip(s, first, strict=True))
                require(at(line, 0) == s and at(line, 1) == first)
                require(all(a+n*d > 0 for tape in line for _, a, d in tape))
                pc, end = check_row(div, line, bs, n-1)
                require(pc == START and end == at(line, 1, False))
                s = at(line, n)
            ticks += sum(n*a + n*(n-1)//2*d for _, a, d in bs)
        require(pc is None)
        return s, ticks
    except ValueError:
        return None


def dense_check():
    cases = steps = rejected = 0
    for w in (2, 3, 4, 5, 33, 49, 80, 127):
        if w <= 5:
            examples = ((div, x, y) for div in (False, True) for x in range(1 << w)
                        for y in (range(1, 1 << (w-1)) if div else range(1 << w)))
        else:
            examples = [(False, -1, 1), (False, -3, -5), (False, 49, -48),
                        (True, 0, 1), (True, 1, 1), (True, (1 << w)-1, (1 << (w-1))-1)]
        for div, x, y in examples:
            expected, tiles = run(div, w, x, y)
            target, raw = run(div, w, x, y, True)
            words = expand(raw)
            assert expand(tiles) == words and expected == target
            assert guided(div, w, x, y, tiles) == (target, len(words))
            cases += 1
            steps += len(words)

    for div, x, y in ((False, -3, -5), (True, 1, 1)):
        _, tiles = run(div, 127, x, y)
        i = next(i for i, (n, _) in enumerate(tiles) if n > 1)
        n, bs = tiles[i]
        j = next(j for j, (_, a, _) in enumerate(bs) if a > 1)
        z, a, d = bs[j]
        bad = [tiles[:-1], tiles + tiles[-1:], tiles[:i] + [(n+1, bs)] + tiles[i+1:]]
        for item in ((z+1, a, d), (z, a+1, d), (z, a, d+1)):
            bad.append(tiles[:i] + [(n, bs[:j]+[item]+bs[j+1:])] + tiles[i+1:])
        bad.append(tiles[:i] + [(n, [bs[1], bs[0], *bs[2:]])] + tiles[i+1:])
        for changed in bad:
            assert guided(div, 127, x, y, changed) is None
            rejected += 1
    return cases, steps, rejected


def predictions():
    for div, x, y in ((False, -1, 1), (False, -3, -5), (False, 49, -48), (True, 1, 1)):
        target, tiles = run(div, W, x, y)
        s, ticks = guided(div, W, x, y, tiles)
        assert s == target == ((), packed(y, W), packed(x % y if div else x*y, W),
                               (), (), packed(x//y, W) if div else ())
        assert ticks == W*((4 if div else 2)*W+(5 if div else 3))+1
        yield f"Guided {'div' if div else 'mul'} {x} {y} steps {ticks}."


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    print("cases, instructions, rejected streams", dense_check())
    print(*predictions(), sep="\n")
