def H(a):
    a=a[:];d=1
    while d<len(a):
        for x in range(len(a)):
            if not x&d:
                a[x],a[x|d]=a[x]+a[x|d],a[x]-a[x|d]
        d*=2
    return a
def center(s):
    return (s+1)%3-1
def small_weight(r):
    return (1<<(7-r))*sum(center(r+1-2*x.bit_count())!=0 for x in range(1<<r))
assert (small_weight(5),small_weight(6))==(84,86)
assert [128+13-3*p-small_weight(6) for p in [0,1]]==[55,52]
assert [128+15-3*p-small_weight(5) for p in [0,1]]==[59,56]
for w in range(2,5):
    for s in [-1,1]:
        B=H([center(5-2*x.bit_count()+s*(-1)**((x&((1<<w)-1)).bit_count()%2)) for x in range(16)])
        assert max(map(abs,B))>=4
print("Verified the small-side peak and the four necessary opposite-side weights.")
