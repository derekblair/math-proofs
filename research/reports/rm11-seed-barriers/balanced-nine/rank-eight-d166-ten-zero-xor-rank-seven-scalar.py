def chi(x,y):
    return 1-2*((x&y).bit_count()%2)
def H(a):
    a=a[:];d=1
    while d<len(a):
        for j in range(len(a)):
            if not j&d:
                a[j],a[j|d]=a[j]+a[j|d],a[j]-a[j|d]
        d*=2
    return a

palette={12,-4,-20,-36}
for t,S in [(2,{1,3}),(6,{3,5,7,9}),(10,{3,5,7,9})]:
    phase=-1 if t==6 else 1
    assert {abs(b) for b in range(-12,13) if 8*b-6*phase*t in palette}==S
for w in range(2,6):
    for s in [-1,1]:
        B=H([(7-2*x.bit_count()+s*chi(x,(1<<w)-1))%3-1 for x in range(32)])
        assert any(abs(b) not in {1,3,5,7,9} for b in B)
B=H([(7-2*x.bit_count())%3-1 for x in range(32)])
assert max(abs(b) for b in B)==9
print("Rank-five six- and seven-point scalar obstructions verified.")
