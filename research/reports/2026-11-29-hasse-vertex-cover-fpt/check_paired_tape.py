"""Execute parsed stack instructions in runs, observing every action word."""
from collections import Counter, defaultdict

from check_affine import packed
from check_paired_columns import divide, multiply, stamp
from check_width import primitive


def tape(x, w):
    return [(b, n) for b, n, _ in packed(x, w)]


def number(t):
    # The last run sign extends. Never allocate a word of the nominal width.
    x = -t[-1][0]
    for b, n in reversed(t[:-1]):
        x = ((x+b) << n)-b
    return x


class Tapes:
    # Observers may require selected instructions to run individually.
    single = frozenset()

    def __init__(self, state=None):
        self.s = defaultdict(list, {k: list(v) for k, v in (state or {}).items()})
        self.hist = Counter()

    def size(self, k):
        return sum(n for _, n in self.s[k])

    def top(self, k):
        return bool(self.s[k][0][0]) if self.s[k] else None

    def pop(self, k, n=1):
        t = self.s[k]
        b, a = t[0]
        assert 0 < n <= a
        if n == a:
            t.pop(0)
        else:
            t[0] = b, a-n
        return bool(b)

    def push(self, k, b, n=1):
        assert b in (False, True) and n > 0
        t = self.s[k]
        if t and t[0][0] == b:
            t[0] = int(b), t[0][1]+n
        else:
            t.insert(0, (int(b), n))

    def emit(self, z, n=1):
        self.hist[z] += n

    def can_pair(self, test, step):
        return True

    def issue(self, tree, n=1):
        z, b = 1, None
        used = set()
        while True:
            op, k, *rest = tree
            if op == ".jump":
                self.emit(z, n)
                return b if k == "b" else k
            if n > 1:
                assert k not in used
                used.add(k)
            if op == ".take":
                b = self.pop(k, n) if self.s[k] else None
                z = 5*z+(0 if b is None else 1+b)
                tree = rest[0][b]
            else:
                assert op == ".put"
                v = b if rest[0] == "b" else rest[0]
                self.push(k, v, n)
                z = 5*z+3+v
                tree = rest[1]

    def loop(self, test, body):
        # Group a single-take loop with no body, a push, or a second
        # independent single-take instruction. All other loops run literally.
        while True:
            n = 1
            if test[0] == ".take" and self.s[test[1]] and body[0] in (".nop", ".step"):
                b, length = self.s[test[1]][0]
                branch = test[2][bool(b)]
                keys = {test[1]}
                while branch[0] == ".put" and branch[1] not in keys:
                    keys.add(branch[1])
                    branch = branch[3]
                if branch == (".jump", True):
                    if body[0] == ".nop":
                        n = length
                    else:
                        code = body[1]
                        if code[0] == ".take" and self.s[code[1]]:
                            length = min(length, self.s[code[1]][0][1])
                            if code[1] not in keys:
                                keys.add(code[1])
                                code = code[2][self.top(code[1])]
                        if (code[0] == ".put" and code[1] not in keys and code[3] == (".jump", None)
                                and self.can_pair(test, body[1])):
                            n = length
            if not self.issue(test, n):
                return
            if n == 1:
                self.run(body)
            elif body[0] == ".step":
                self.issue(body[1], n)

    def run(self, tree):
        op, *args = tree
        if op == ".seq":
            self.run(args[0])
            self.run(args[1])
        elif op == ".test":
            self.run(args[1] if self.issue(args[0]) else args[2])
        elif op == ".step":
            self.issue(args[0])
        elif op == ".loop":
            self.loop(*args)
        elif op in ("addFlow", "subFlow", "mulFlow", "divFlow"):
            self.arithmetic(op, args[0])
        else:
            assert op == ".nop", op

    def ripple(self, x, y, save, subtract):
        c = int(subtract)
        while self.s[x]:
            a, i = self.s[x][0]
            b, j = self.s[y][0]
            carry, digit = divmod(a+(b ^ subtract)+c, 2)
            z = stamp(1+a, 1+b, 3+digit)
            n = min(i, j) if carry == c and z not in self.single else 1
            self.pop(x, n)
            self.pop(y, n)
            self.push(save, digit, n)
            self.emit(z, n)
            c = carry
        assert not self.s[y]
        self.emit(5)

    def columns(self, div, w, a, b):
        if div:
            return divide(self.hist, w, a, b)
        return None, multiply(self.hist, w, a, b)

    def arithmetic(self, op, u):
        x, y, out, f, s, r, q = (u[k] for k in "lhs rhs out factor saved result quo".split())
        w = self.size(x)
        assert len(set(u.values())) == 7 and w == self.size(y) and w > 0
        assert not any(self.s[k] for k in (out, f, s, r, q))
        if op in ("addFlow", "subFlow"):
            self.ripple(x, y, s, op == "subFlow")
            self.run(primitive("moveAll", s, out))
            return
        if op == "divFlow":
            # All divisions visited on the empty input are nonnegative.
            for k in (x, y):
                self.run(primitive("moveAll", k, s))
                assert self.top(s) is False
                self.run(primitive("moveAll", s, k))
        self.run(primitive("moveAll", x, f))
        while self.s[y]:
            b, n = self.s[y][0]
            self.pop(y, n)
            self.push(s, b, n)
            self.push(out, 0, n)
            self.emit(stamp(1+b, 3+b, 3), n)
        self.emit(5)
        self.run(primitive("moveAll", s, y))
        a, b = number(self.s[f][::-1]), number(self.s[y])
        assert self.s[out] == [(0, w)]
        self.s[f] = []
        quotient, value = self.columns(op == "divFlow", w, a, b)
        self.s[out] = tape(value, w)
        if quotient is not None:
            self.s[q] = tape(quotient, w)
        self.run(primitive("dropAll", y))
        if op == "divFlow":
            self.run(primitive("dropAll", out))
            self.run(primitive("moveWord", q, out, s))
