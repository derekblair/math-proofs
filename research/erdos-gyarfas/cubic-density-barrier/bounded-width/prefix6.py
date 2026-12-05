from itertools import combinations
pairs=list(combinations(range(6),2))
peak=0
for mask in range(1<<len(pairs)):
    a=[0]*6
    for i,(x,y) in enumerate(pairs):
        if (mask>>i)&1:
            a[x]|=1<<y
            a[y]|=1<<x
    if all((a[x]&a[y]).bit_count()<=1 for x,y in pairs):
        peak=max(peak,mask.bit_count())
assert peak==7
print('All 32768 labelled six-vertex edge masks: C4-free maximum edges is 7')
