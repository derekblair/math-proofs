from itertools import combinations
def ch(a,x):
    return (-1)**((a&x).bit_count()%2)
C={0,1,2,4,8,15}
assert {x^y for x,y in combinations(C,2)}==set(range(1,16))
r=lambda t: (-1)**(t.bit_count()*(t.bit_count()+1)//2)
for t in range(1,16):
    s=sum(ch(t,x) for x in C)
    assert s in (-2,2) and r(t)==-s//2
    matches=[u for u in range(16) if r(u)*r(u^t)==r(t)]
    assert 0 in matches and t in matches and len(matches)==8
    assert (len(matches)-2)//2==3<4
A=[sum((((7-2*x.bit_count()+1)%3)-1)*ch(y,x)
       for x in range(64)) for y in range(64)]
assert max(map(abs,A))==27 and 2*27>36
assert all((15+3*k)//4<15 for k in range(15))
print("Circuit differences, outlier bit, integer peak and quotient-pair counts passed.")
