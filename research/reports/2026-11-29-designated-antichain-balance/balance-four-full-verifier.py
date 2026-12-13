"""Solver-free exact certificate for the four-label endpoint matrix obstruction."""
from itertools import combinations, permutations
from fractions import Fraction

labels = tuple(range(4))
endpoint_pairs = tuple(permutations(labels, 2))
variables = ("C",) + tuple(f"L{i}" for i in labels) + tuple(f"R{j}" for j in labels) + tuple(f"K{i}{j}" for i,j in endpoint_pairs)
pos = {v:i for i,v in enumerate(variables)}

def row(terms):
    a = [0]*len(variables)
    for variable, coeff in terms:
        a[pos[variable]] += coeff
    return a


def signs(i,j,a,b):
    x,y = [k for k in labels if k != i and k != j]
    return sum(int(w.index(a) < w.index(b)) for w in [(i,x,y,j),(i,y,x,j)]) - 1

# Each base row is Z - 3 times the forward signed numerator <= 0.
base = [row((v, 1-3*signs(i,j,a,b))
            for i,j in endpoint_pairs
            for v in ("C",f"L{i}",f"R{j}",f"K{i}{j}"))
        for a,b in combinations(labels,2)]

# side 0: column, side 1: row. Partition excesses by the bits of S.
# Product competition implies q * sum(S) <= p * base OR p * sum(complement) <= q * base.
def split(side, fixed, S, p, q):
    if side == 0:
        excess = [(f"L{i}",) + (() if i==fixed else (f"K{i}{fixed}",)) for i in labels]
        B = ("C",f"R{fixed}")
    elif side == 1:
        excess = [(f"R{j}",) + (() if j==fixed else (f"K{fixed}{j}",)) for j in labels]
        B = ("C",f"L{fixed}")
    else:
        raise AssertionError("bad split axis")
    assert 0 < S < 15 and p > 0 and q > 0
    s = tuple(v for i in labels if S>>i&1 for v in excess[i])
    t = tuple(v for i in labels if not (S>>i&1) for v in excess[i])
    return (row([(v,q) for v in s]+[(v,-p) for v in B]),
            row([(v,p) for v in t]+[(v,-q) for v in B]))

cuts = {17:(0,0,6,2,1),
        60:(0,2,7,1,1),
        78:(0,3,6,1,1),
        79:(0,3,6,1,2),
        123:(1,0,7,1,1),
        124:(1,0,7,1,2),
        142:(1,1,6,1,2),
        146:(1,1,7,2,1),
        188:(1,3,7,2,1)}
tree = {"u":124,"l":{"u":79,"l":{"u":60,"l":{"u":146,"l":{"u":188,"l":[[0,15],[3,38],[5,4],[6,42],[7,27],[8,6],[9,12],[10,45]],"r":[[2,3],[3,8],[5,1],[6,15],[7,18],[8,6],[9,3],[10,9]]},"r":[[2,1],[3,2],[6,9],[7,2],[8,9],[9,1]]},"r":{"u":142,"l":{"u":17,"l":[[0,6],[3,16],[5,2],[6,18],[7,15],[8,18],[9,18],[10,6]],"r":[[0,2],[3,4],[6,6],[7,3],[8,6],[9,6],[10,3]]},"r":[[0,3],[3,10],[5,2],[6,18],[7,15],[8,9],[9,6]]}},"r":[[0,4],[3,6],[4,2],[6,9],[7,9]]},"r":{"u":79,"l":[[1,2],[3,6],[5,4],[6,9],[7,9]],"r":{"u":123,"l":{"u":78,"l":[[0,2],[1,1],[3,8],[5,4],[6,6],[8,6],[9,15]],"r":[[0,2],[3,3],[4,1],[8,9],[9,9]]},"r":{"u":78,"l":[[1,1],[3,3],[5,2],[8,9],[9,9]],"r":[[0,2],[3,2],[5,2],[8,3],[9,3]]}}}}

def verify(tree, pool):
    if isinstance(tree, list):
        assert tree and all(0 <= i < len(pool) and c > 0 for i,c in tree)
        h = [sum(c*pool[i][v] for i,c in tree) for v in range(len(variables))]
        # First coordinate multiplies C>0; all other variables are nonnegative.
        assert h[0] > 0 and min(h[1:]) >= 0
        m = sum(c for i,c in tree if i < len(base))
        assert m > 0
        return 1, h[0], Fraction(h[0],3*m)
    a,b = split(*cuts[tree["u"]])
    l,lc,lmargin = verify(tree["l"],pool+[a])
    r,rc,rmargin = verify(tree["r"],pool+[b])
    return l+r,min(lc,rc),min(lmargin,rmargin)

if __name__=="__main__":
    n,m,margin = verify(tree,base)
    assert n == 12 and m > 0 and margin == Fraction(5,3)
    print(f"Verified {n} exact integer Farkas leaves, minimum positive C coefficient {m}, normalized margin constant {margin}.")
