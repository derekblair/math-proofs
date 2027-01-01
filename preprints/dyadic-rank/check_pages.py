"""Small independent model of the fixed words and the free-page suffix."""
from collections import Counter
from itertools import product


def width(n):
    g = n.bit_length()
    return g*(5*n*n+n**3) + n*n+n**3 + 1+15*g+(n+1).bit_length()


def encode(n, page):
    """Concatenate from high to low, last cell first within an array."""
    headers, images, heads, data, ticket = page
    g, k = n.bit_length(), (n+1).bit_length()
    assert len(headers) == n*n and len(images) == n**3
    z = size = 0

    def push(value, bits):
        nonlocal z, size
        assert 0 <= value < 1 << bits
        z, size = (z << bits) | value, size+bits

    for x, y, end in reversed(headers):
        assert x < n and y < n
        push(x, g)
        push(y, g)
        push(end, 3*g)
    for x in reversed(images):
        assert x < n
        push(x, g)
    push(heads, n*n)
    push(data, n**3)
    push(int(ticket is not None), 1)
    if ticket is None:
        push(0, 15*g+k)
    else:
        for h, d in ticket[:3]:
            push(h, 2*g)
            push(d, 3*g)
        push(ticket[3], k)
    assert size == width(n)
    return z


def decode(n, z):
    """Read the low ticket, then the maps and arrays in address order."""
    def pop(bits):
        nonlocal z
        z, low = divmod(z, 1 << bits)
        return low

    g = n.bit_length()
    peak = pop((n+1).bit_length())
    pairs = [divmod(pop(5*g), 1 << (3*g)) for _ in range(3)]
    ticket = (*reversed(pairs), peak) if pop(1) else None
    data, heads = pop(n**3), pop(n*n)
    images = tuple(pop(g) for _ in range(n**3))
    headers = []
    for _ in range(n*n):
        end = pop(3*g)
        x, y = divmod(pop(2*g), 1 << g)
        headers.append((x, y, end))
    assert z == 0
    return tuple(headers), images, heads, data, ticket


def samples(n):
    g = n.bit_length()
    e, u = n*n, n**3
    for x in range(e+1):
        for y in range(u+1):
            headers = tuple((a, b, (a*n+b+y) % (1 << (3*g)))
                            for a, b in product(range(n), repeat=2))
            images = tuple((i+x) % n for i in range(u))
            yield headers, images, ((1 << x)-1) << (e-x), ((1 << y)-1) << (u-y), (
                (e-x, u-y), (e, u), (x, y), (x+y) % (n+2))


def visit(n, m, counts):
    """Exhaust reachable words, including the dirty prefix of the stack."""
    e, u = n*n, n**3
    requests = {(0, 0, 0), (e, 0, int(n > 0)), (e, u, n+1 if n else 0)}
    initial = ((0,)*m, tuple(range(m)), 0)
    todo, seen = [initial], {initial}
    while todo:
        words, ids, top = todo.pop()
        counts['states'] += 1
        pages = [decode(n, z) for z in words]
        free = {i for i, a in enumerate(pages) if a[-1] is None}
        assert set(ids[top:]) == free and top == m-len(free)
        assert top < 1 << m.bit_length()
        for op in [*requests, *range(m)]:
            cells, numbers = list(words), list(ids)
            if isinstance(op, tuple):
                if not free:
                    counts['full'] += 1
                    continue
                i = ids[top]
                headers, images, heads, data, old = pages[i]
                assert old is None and heads == data == 0
                x, y, peak = op
                t = ((0, 0), (x, y), (x, y), peak)
                a = tuple((j//n, j % n, (j+1)*n if y else 0) for j in range(x))
                b = tuple(j % n for j in range(y))
                page = a+headers[x:], b+images[y:], (1 << x)-1, (1 << y)-1, t
                height = top+1
                counts['claims'] += 1
            else:
                i = op
                if i in free:
                    counts['empty'] += 1
                    continue
                height = top-1
                assert height >= 0
                numbers[height] = i
                page = (*pages[i][:2], 0, 0, None)
                counts['returns'] += 1
            cells[i] = encode(n, page)
            assert decode(n, cells[i]) == page
            assert all(cells[j] == words[j] for j in range(m) if i != j)
            state = tuple(cells), tuple(numbers), height
            if state not in seen:
                seen.add(state)
                todo.append(state)


def fill(d, b, count):
    return count*(3*d+b+2)+4*d+2


def costs(n, m):
    g, d = n.bit_length(), m.bit_length()
    b = width(n)
    ticket = 1+15*g+(n+1).bit_length()
    setup = g+1+fill(2*g, 1, n*n)+fill(3*g, 1, n**3)+fill(1, ticket, 1)
    if n:
        setup += fill(2*g, 5*g, n*n)+fill(3*g, g, n**3)
    traffic = 5*(b+d+1)+2*(2*d+1)+3*d+4
    assert traffic == 5*b+12*d+11
    return b, m*(b+d)+d, setup+fill(d, b, m)+fill(d, d, m)+d, traffic


if __name__ == '__main__':
    assert __debug__
    # Header zero is the low header field. Its high ID is the first endpoint.
    example = (((1, 0, 7),) + ((0, 0, 0),)*3, (0,)*8, 0, 0, None)
    assert encode(2, example) == ((1 << 8) + 7) << (33 + 12 + 16)
    checks = 0
    for n in range(6):
        for page in samples(n):
            assert decode(n, encode(n, page)) == page
            checks += 1
    stats = Counter()
    for n, m in product(range(3), range(4)):
        visit(n, m, stats)
    print('round trips', checks)
    print('reachable', dict(stats))
    print('n=5 m=5, page bits, store bits, setup, traffic', costs(5, 5))
