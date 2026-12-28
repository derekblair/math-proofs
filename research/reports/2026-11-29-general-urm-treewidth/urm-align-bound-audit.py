"""Check the sweep inequalities as integer polynomial identities.

Each key is a sorted tuple of variable names, including repetitions.
After substitutions every variable ranges over all nonnegative integers.
This checks coefficients of the stated cost formulas, not Lean execution.
"""
from collections import Counter
from dataclasses import dataclass


@dataclass(frozen=True)
class Poly:
    terms: dict

    @staticmethod
    def wrap(x):
        return Poly({(): x}) if isinstance(x, int) else x

    def __add__(self, other):
        result = Counter(self.terms)
        result.update(self.wrap(other).terms)
        return Poly(dict(result))

    __radd__ = __add__

    def __mul__(self, other):
        result = Counter()
        for a, u in self.terms.items():
            for b, v in self.wrap(other).terms.items():
                result[tuple(sorted(a+b))] += u*v
        return Poly(dict(result))

    __rmul__ = __mul__


def variable(name):
    return Poly({(name,): 1})


def check(b, m, j, join, counts):
    counts["regions"] += 1
    w, u, d, extra = map(variable, ("w", "u", "d", "extra"))
    visits = 1+extra
    q = m+j+int(not join)
    h = b+q

    def covers(label, budget, cost):
        residual = Poly.wrap(budget)+(-1)*cost
        negative = {k: v for k, v in residual.terms.items() if v < 0}
        assert not negative, (label, b, m, j, join, negative)
        counts["inequalities"] += 1
        counts["positive coefficients"] += sum(v > 0 for v in residual.terms.values())
        counts["zero coefficients"] += sum(v == 0 for v in residual.terms.values())

    def child(m, w, first, last):
        size = b*(2+w)+m*(1+3*w)
        gap = b+2*m*w+m
        length = b+m
        gates = length*(length*(6*(d+1)+(6*w+2)+2+2+1)+3)
        compare = length*(length*(59*(w+d)+62)+15)+2
        load = 86*size+11*(3*b+m+3)+67
        fork = 18*size+3
        measure = fork+(6*b+1)+(4*b*(1+w)+1)+(6*m*(1+3*w)+1)
        masks = 3*(first+m+last)+15*b+6
        route = fork+(10*b+1)+(4*gap+1)+(length*(25*w+5)+1)+masks
        covers("marked read", 64*gates+100, load)
        covers("measurement", 16*gates+6, measure)
        covers("child route", 16*gates+3*(first+last)+12, route)
        return gates, compare, load, measure, route

    price, serial, loads, measured, ports = child(m, w, q, j)
    fixed = h*(h*(6*d+1+5*(d+1))+(2*(d+1)+1)+2+1)
    packet = h*(25*d+5)+4
    handoff = 28*(h*d)+7
    covers("packet", 4*fixed+4, packet)
    covers("handoff", 14*fixed+7, handoff)
    price += fixed+1
    serial += h*(h*(96*d+57)+54*d+54)+2+1
    measured += 3*q+5*b+2
    ports += packet+handoff+(4*h+1)+(18*(b+m)+3)+(8*(b+m)+2)
    if join:
        right, test, load, scan, route = child(j, u, 0, 0)
        price += right+5*b+2
        serial += test+7
        loads += load
        measured += scan
        ports += route+(8*(b+j)+2)
    init = 33*b+7+(7*b+1)*(5*(7*b+1)+16)+4
    setup = 18*b+3+init+(4 if join else 2)
    # Omit the nonnegative mask and advance gates on the budget side.
    covers("tests", 32*price, serial)
    covers("tests plus loads", 132*visits*price, visits*serial+loads)
    covers("dimensions and markers", 43*price, setup)
    covers("measurement and seed", 16*price, measured)
    covers("alignment including both exits", 32*price, ports)
    old = visits*price+variable("clock")
    covers("whole group", 224*old, old+setup+loads+measured+visits*(serial+ports))


if __name__ == "__main__":
    x = variable("x")
    assert ((1+x)*(1+(-1)*x)).terms == {(): 1, ("x",): 0, ("x", "x"): -1}
    counts = Counter()
    # For example the quadratic old-side price pays a linear width
    # charge only once the nonempty side has length at least one.
    for b in (0, 1+variable("b")):
        for m in (0, 1+variable("m")):
            check(b, m, 0, False, counts)
            for j in (0, 1+variable("j")):
                check(b, m, j, True, counts)
    print("Sweep price coefficients", counts)
