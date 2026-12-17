from itertools import product
base4 = ((0,0,0,0),(0,0,0,1),(0,0,0,2),(0,0,1,0),(0,1,0,0),(0,2,2,0))
mark6 = (0,1,0,2,2,1)
def rot(w,t): return tuple((x-t)%3 for x in w)
def counts(w,c):
    delta=[(x-y)%3 for x,y in zip(w,c)]
    return tuple(delta.count(h) for h in range(3))
def tight6(w):
    return all(counts(w,row)==(2,2,2) for row in zip(*base4))
valid_w = {w for w in product(range(3),repeat=6) if tight6(w)}
assert valid_w == {rot(mark6,t) for t in range(3)}
print("Rigid-block balanced markings", sorted(valid_w))

w0=(0,0,0,1,1,2,2)
start5=tuple((x-d)%3 for x,d in zip(w0,(0,0,0,0,2,2,2)))
start6=w0
a5=rot(mark6,1)
a6=b5=b6=rot(mark6,2)
def good(w,r,s):
    hh5=counts(w+r+s,start5+a5+b5)
    hh6=counts(w+r+s,start6+a6+b6)
    return min(hh5)>=2 and max(hh5)<=11 and min(hh6)>=1 and max(hh6)<=12
assert sum(good(w0,a,b) for a,b in product(valid_w,repeat=2))==0
print("Fixed start: no valid joint marking among 9 possibilities")
escape=next((w,a,b) for w in product(range(3),repeat=7)
            if tuple(w.count(c) for c in range(3))==(3,2,2)
            for a,b in product(sorted(valid_w),repeat=2) if good(w,a,b))
assert escape[0]!=w0
print("Change the starting marking to escape:",escape)
