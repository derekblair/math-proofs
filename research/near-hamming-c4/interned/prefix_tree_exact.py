"""Literal independent semantic control for exact canonical binary row trees."""
from random import Random

class CanonicalRows:
    def __init__(self, n):
        self.n = n
        self.h = (n - 1).bit_length()
        self.nodes = [None, None]
        self.interned = {}
        self.empty = [0]
        for level in range(1, self.h + 1):
            t = self.empty[-1]
            self.empty.append(self.intern(level, t, t))
    def intern(self, level, a, b):
        key = (level, a, b)
        if key not in self.interned:
            self.interned[key] = len(self.nodes)
            self.nodes.append((a,b))
        return self.interned[key]
    def row(self, S):
        root = self.empty[self.h]
        def setbit(node, level, j):
            if not level:
                return 1
            a,b = self.nodes[node]
            if (j >> (level-1)) & 1:
                b = setbit(b, level-1, j)
            else:
                a = setbit(a, level-1, j)
            return self.intern(level, a, b)
        for j in S:
            assert 0 <= j < self.n
            root = setbit(root,self.h,j)
        return root
    def differences(self, root_a, root_b, limit):
        out, calls = [], 0
        def visit(a,b,level,prefix):
            nonlocal calls
            calls += 1
            if a == b:
                return
            if not level:
                out.append((prefix,a-b))
                return
            la,ra = self.nodes[a]
            lb,rb = self.nodes[b]
            visit(la,lb,level-1,prefix)
            if len(out) < limit:
                visit(ra,rb,level-1,prefix+(1<<(level-1)))
        visit(root_a,root_b,self.h,0)
        assert calls <= 1 + 2*self.h*len(out)
        return out,calls

rng = Random(554898)
trials = 0
for h in range(1,9):
    for n in sorted({(1<<h)-1,1<<h}):
        t = CanonicalRows(n)
        family = [set(),set(range(n))]
        for _ in range(90):
            S = {j for j in range(n) if rng.random() < .5}
            family.append(S)
            family.append(S ^ set(rng.sample(range(n),rng.randrange(min(n,12)+1))))
        roots = [t.row(S) for S in family]
        assert roots == [t.row(sorted(S,reverse=True)) for S in family]
        pairs = [(i,i) for i in range(len(family))]+[(i,i+1) for i in range(len(family)-1)]
        pairs += [(rng.randrange(len(roots)),rng.randrange(len(roots))) for _ in range(300)]
        for a,b in pairs:
            A,B=family[a],family[b]
            expected=[(j,1 if j in A else -1) for j in sorted(A^B)]
            assert (roots[a]==roots[b]) == (not expected)
            for cap in (1,2,5,15,n+1):
                got,steps=t.differences(roots[a],roots[b],cap)
                assert got==expected[:cap]
                trials+=1
print(f"PASS {trials} exact truncated and full signed differences")
