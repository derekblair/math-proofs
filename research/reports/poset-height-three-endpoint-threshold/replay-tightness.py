"""Exact endpoint checks for a sharp family for the separator method."""
import collections

def fixture(u):
    assert u >= 4
    R = 2*u+1
    t = R+2
    m = 2*R+3
    edges = {(i,i) for i in range(1,R+1)}
    edges |= {(i,i+2 if i+2<R else 2) for i in range(2,R,2)}
    for i,j in ((1,2),(R,4)):
        edges.remove((i,i))
        edges.remove((j,j))
        edges.update(((i,j),(j,i)))
    minima = {(1,j) for j in range(1,t)}
    minima |= {(1,t+j) for j in range(1,R+1,2)}
    maxima = {(i,m) for i in range(t+1,m+1)}
    maxima |= {(1+i,m) for i in range(1,R+1,2)}
    middle = {(1+i,t+j) for i,j in edges} | {(t,t)}
    return m,t,minima,maxima,middle

def check(u):
    m,t,mins,maxs,mids = fixture(u)
    assert len(mids)==3*u+2
    assert mins.isdisjoint(maxs) and mins.isdisjoint(mids) and maxs.isdisjoint(mids)
    assert max(l for l,_ in mids)==min(r for _,r in mids)==t
    assert min(r for _,r in mids)>1 and max(l for l,_ in mids)<m
    assert m == 2*((2*len(mids)+1)//3)+3
    left = collections.defaultdict(list)
    right = collections.defaultdict(list)
    for l,r in sorted(mins|maxs|mids):
        assert 1<=l<=r<=m
        left[l].append(r)
        right[r].append(l)
    assert set(left)==set(right)==set(range(1,m+1))
    for ends in left.values():
        assert all(len(left[q])!=1 for p,q in zip(ends, ends[1:]) if q==p+1)
    for starts in right.values():
        starts.sort()
        assert all(len(right[p])!=1 for p,q in zip(starts,starts[1:]) if q==p+1)

if __name__ == "__main__":
    for u in range(4, 204):
        check(u)
    print("200 exact fixtures: canonical and no singleton-separator pair, at m=2 floor((2s+1)/3)+3")
