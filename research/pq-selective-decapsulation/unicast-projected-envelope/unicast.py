"""Deterministic synthetic GF(256) and wire tests. This is not a KEM implementation."""
import random
from fractions import Fraction

def mul(a, b):
    z = 0
    while b:
        if b & 1:
            z ^= a
        a = (a << 1) ^ (0x11B if a & 128 else 0)
        b >>= 1
    return z

M = [bytes(mul(a, b) for b in range(256)) for a in range(256)]
I = [0] + [M[a].index(1) for a in range(1, 256)]  # also verifies every nonzero element invertible

def solve(rows, n):
    rows = [bytearray(r) for r in rows]
    pivots = []
    for col in range(n):
        i = next((i for i in range(len(pivots), len(rows)) if rows[i][col]), None)
        if i is None:
            continue
        j = len(pivots)
        pivots.append(col)
        rows[i], rows[j] = rows[j], rows[i]
        ri = rows[j]
        m = M[I[ri[col]]]
        ri[:] = bytes(m[v] for v in ri)
        for i, r in enumerate(rows):
            if i != j and r[col]:
                m = M[r[col]]
                r[:] = bytes(a ^ m[b] for a, b in zip(r, ri))
    assert all(any(r[:-1]) or not r[-1] for r in rows)
    ans = [0]*n
    for j, col in enumerate(pivots):
        ans[col] = rows[j][-1]
    return ans

def powers(x, n):
    out = [1]
    for _ in range(1,n):
        out.append(M[x][out[-1]])
    return out

def evalp(p, x):
    y = 0
    for a in reversed(p):
        y = M[y][x] ^ a
    return y

def recover(xs, ys, t, e):
    q = len(xs)
    assert q == t+2*e
    rows = []
    for x,y in zip(xs,ys):
        xx = powers(x,t+e)
        rows.append(xx + [M[y][v] for v in xx[:e+1]])
    sol = solve(rows,q)
    quotient = [0]*t
    rem, locator = sol[:t+e],sol[t+e:]+[1]
    for j in reversed(range(t)):
        quotient[j] = a = rem[j+e]
        for d,b in enumerate(locator):
            rem[j+d] ^= M[a][b]
    assert not any(rem)
    assert sum(evalp(quotient,x)!=y for x,y in zip(xs,ys)) <= e
    return quotient

def width(q):
    return (256+q-28-1)//(q-28)

def helper(q):
    return ((88-q)*width(q)+7)//8

def wire(q, shared):
    return (7837+2496*q if shared else 72957+1088*q)+helper(q)

def cost_checks():
    for shared, cost in [(True,82109),(False,106397)]:
        assert min((wire(q,shared),q) for q in range(29,57)) == (cost,29)
    assert [q for q in range(29,57) if wire(q,True)<wire(q,False)] == list(range(29,47))
    assert (helper(29),helper(30),helper(56)) == (1888,928,40)
    assert wire(29,False)-wire(29,True)==24288
    assert all(7837+2496*q>82109 for q in range(30,1000))
    assert all(72957+1088*q>106397 for q in range(31,1000))
    assert (wire(56,True),wire(56,False)) == (147653,133925)
    print("wire min q=29:",wire(29,True),wire(29,False),"saving:",Fraction(24288,106397))
    print("batched full unicast wins for exactly q=29..46")
    assert [r for r in range(1000) if 397600+r*82109<75776+r*106397] == list(range(14,1000))
    assert 56*2464==137984>133925
    print("mandatory56:",wire(56,True),wire(56,False),"header only lower:",56*2464)
    print("full-unicast roster crossover: 14 records")

def coder_checks():
    rng = random.Random(14129)
    for trial,bad in enumerate((0,1,3,8,11,12,12,12)):
        X = [list(rng.randbytes(32)) for _ in range(64)]
        P = [solve([powers(i,5)+[X[i][j]] for i in range(5)],5) for j in range(32)]
        helper_offset = [[X[i][j]^evalp(P[j],i) for j in range(32)] for i in range(64)]
        assert len(bytes(x for row in helper_offset[5:] for x in row)) == 1888
        assert not any(any(row) for row in helper_offset[:5])
        available = rng.sample(range(64),56)
        queried = sorted(rng.sample(available,29))
        faulty_indexes = set(rng.sample(queried,bad))
        X1 = [row.copy() for row in X]
        for i in faulty_indexes:
            X1[i] = [v^rng.randrange(1,256) for v in X1[i]]
        res = [recover(queried,[X1[i][j]^helper_offset[i][j] for i in queried],5,12)
               for j in range(32)]
        assert res == P
        assert bytes(p[4] for p in res) == bytes(p[4] for p in P)
    # Exposure equations: every choice of degree-four byte extends uniquely
    # for any four distinct exposed i. The high 32 bytes follow lane-wise.
    for _ in range(3):
        points = rng.sample(range(64),4)
        targets = list(rng.randbytes(4))
        worlds = set()
        for a4 in range(256):
            lo=solve([powers(i,4)+[y^M[a4][powers(i,5)[4]]] for i,y in zip(points,targets)],4)
            p=lo+[a4]
            assert [evalp(p,i) for i in points]==targets
            worlds.add(tuple(p))
        assert len(worlds)==256
    print("actual GF256 synthetic checks: 256 length-29 decodes, including 96 at radius 12;"
          " 768 exhaustive high-coefficient completions")

if __name__ == "__main__":
    cost_checks()
    coder_checks()
