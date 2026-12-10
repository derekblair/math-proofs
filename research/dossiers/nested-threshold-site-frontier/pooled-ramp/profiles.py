from itertools import combinations_with_replacement
def cover(e,q=5):
    a,b,c=e
    return a+b+c-max(x+min(c,min(a-x,q)+min(b-x,q)) for x in range(min(a,b,q)+1))
rank=lambda a:max(0,min(2,a-33))
E=[e for e in combinations_with_replacement(range(36),3) if cover(e)<=63]
F=[e for e in combinations_with_replacement(range(7),3) if cover(e)<=6]
assert max(2+sum(map(rank,e)) for e in E)==4
assert min(sum(rank(40-i) for i in f) for f in F)==5
print(len(E),"privacy cut profiles,",len(F),"outage profiles")
