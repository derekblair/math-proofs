"""Check the complete search and return loop, starting before any child.

The dimensions below exercise small frames. They need not describe a
poset. Parse the original control including all recursive returns. As
in check_successor_replay, use rational determinants and formula times
for determinant and division. Check the answer separately by convolution.
"""
from functools import lru_cache
from pathlib import Path

from check_interpolation import entries, reference
from check_segments import unary_list
from check_successor_clock import ordinary_matrix, successor
from check_successor_replay import LevelMachine, program, signed
from check_unit_clock import route


@lru_cache(None)
def negative(h, m, r, t):
    d = reference["det"](ordinary_matrix(h, m, r, t))
    assert d
    return d < 0


def trial(h, W, m, targets, t, *, wrapped=False):
    """Targets in active-first stack order, with arbitrary suspended words."""
    pop = targets[::-1]
    M, r = len(m), len(pop)
    D, B = entries(h)
    matrix = [[D[k][j]+t*B[k][j] for j in range(r)] for k in range(M)]
    answer = 0 if any(x < 0 for x in pop) else int(reference["reference"](matrix, pop, m))

    def step(h, W, mult, p, level):
        return successor(h, W, mult, p, level, negative(h, mult, len(p), t))

    ticks = route(h, W, pop, m, step)
    if wrapped:
        assert r > 0
        ticks += 16*W+14

    def pack(xs):
        return [bit for x in xs for bit in signed(W, x)]

    start = dict(pw=[True]*W, core=[True]*h, z=signed(W, t), work4=unary_list(m),
                 work0=pack(targets), work10=[True]*M, work11=[True]*(r-int(wrapped)),
                 work19=unary_list([3]), work20=pack([-5]), work22=[True, False],
                 work24=pack([-13]), work25=pack([7, -1]))
    machine = LevelMachine([], 10**100)
    machine.stacks.update({key: bits[::-1] for key, bits in start.items()})
    entry = "rootFlow" if wrapped else "route"
    machine.run(program(entry))
    end = dict(start, total=signed(W, answer))
    assert machine.contents() == {key: bits for key, bits in end.items() if bits}
    assert machine.clock == ticks, (targets, machine.clock, ticks)
    print(f"{entry} h={h} W={W} m={m} t={t} targets={targets} answer={answer} ticks={ticks}.",
          flush=True)
    return answer, ticks


SMALL = ((), (-1, 1), (0, 1), (2, 0), (1, 1, 1), (3, 1), (1, -1), (2, 2))


def check():
    driver = (Path(__file__).resolve().parents[3] / "lean/HasseCoverChecks.lean").read_text()
    for targets in SMALL:
        answer, ticks = trial(1, 12, (2,), targets, 2)
        arg = "["+",".join(map(str, targets))+"]"
        assert f"Positive.recursiveFrame {arg} {answer} {ticks}" in driver
    # The first wrapped example also requires child successors, the
    # second a negative ordinary determinant and zero replacements.
    trial(1, 16, (2,), (0, 2, 2), 2, wrapped=True)
    trial(1, 20, (1, 2), (2, 1), 3, wrapped=True)
    trial(2, 24, (1, 2), (1, 1, 2), 2, wrapped=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    check()
