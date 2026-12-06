"""Check the signed one-generator cases and the sharp torus example."""
from itertools import product

# Index by the signs of levels 1 and 2; level 0 is positive up to b -> -b.
W16 = {
    (1, 1):  "0202021010202121",
    (1,-1):  "0202021012012021",
    (-1,1):  "0202021202102101",
    (-1,-1): "0202021202120101",
}
W8 = {1: "02021201", -1: "02021021"}

def step(state, edge, signs, period=None, level_period=None):
    side, level, point = state
    direction = 1 if side == 0 else -1
    if edge == 1:
        level += direction
    elif edge == 2:
        point += direction * signs[level % len(signs)]
    if period is not None:
        point %= period
    if level_period is not None:
        level %= level_period
    return (1 - side, level, point)

def valid(word, signs, period=None):
    states = [(0, 0, 0)]
    for edge in map(int, word):
        states.append(step(states[-1], edge, signs, period))
    assert all(0 <= s[1] < 3 for s in states)
    assert states[-1] == states[0] and len(set(states[:-1])) == len(word)
    return max(s[2] for s in states) - min(s[2] for s in states)

for a,b in product((1,-1), repeat=2):
    assert valid(W16[a,b], (1,a,b)) == 3
    assert valid(W8[a], (1,a,b), 3) <= 2
    assert valid("0202", (1,a,b), 2) <= 1

# Each cycle has a left vertex. Left translations in both coordinates
# send that vertex to the origin.
def count_short_cycles(length):
    origin = (0, 0, 0)
    count = 0
    def visit(state, seen, depth):
        nonlocal count
        for edge in range(3):
            nxt = step(state, edge, (1,), 17, 17)
            if depth + 1 == length:
                count += int(nxt == origin)
            elif nxt not in seen:
                visit(nxt, seen | {nxt}, depth + 1)
    visit(origin, {origin}, 0)
    return count

assert [count_short_cycles(l) for l in (4,8,16)] == [0,0,288]
print("PASS: 12 signed local witnesses; sharp (4, 8, 16)-cycle counts from the torus origin: (0, 0, 288).")
