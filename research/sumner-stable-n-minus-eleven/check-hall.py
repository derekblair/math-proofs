"""Independent arithmetic and literal shape checks, not a finite-host enumeration."""
from pathlib import Path
from math import comb

checks = 0
for r in range(3, 21):
    for s in range(r, r + 40):
        d = s + (r + 1) // 2 + 1
        n = s + r + 2
        N = 2*d + r - 1
        assert N == 2*n - (3 if r % 2 == 0 else 2)
        assert (N-1)//2 >= r+1 and 2*d-1 >= 3
        for h in range(r+1,N):
            m = N-h
            exact = h*m - m*(d-1) + comb(m,2)
            assert 2*exact == m*(h+r)
            assert exact > r*m
            checks += 1
        # b bounds are exactly the feasible subset demand interval for k<r;
        # for k=r the demand is the full total s.
        for k in range(1,r+1):
            for b in range((s if k==r else k),s-(r-k)+1):
                upper = k*(b-1)+comb(k,2)+k*(r-k)+2*k
                lower = k*d-1
                assert lower > upper
                assert 2*(lower-upper) >= k*(1+r-k)-2 >= r-2 > 0
                checks += 1

adj = [[] for _ in range(21)]
def arc(a,b):
    adj[a].append((b,1))
    adj[b].append((a,-1))
nxt=5
for c,q in enumerate((9,2,2,2),1):
    arc(c,0)
    for j in range(q):
        arc(c,nxt)
        nxt+=1
assert nxt==20
arc(20,1)
def code(v,parent,sign):
    return '('+''.join(sorted(('+' if sign*d==1 else '-')+code(w,v,sign)
                             for w,d in adj[v] if w!=parent))+')'
key=code(1,-1,-1)
assert key=='(+()-()-()-()-()-()-()-()-()-()-(+(-()-())+(-()-())+(-()-())))'
assert key in Path(__file__).with_name('sumner-stable-n-minus-eleven-replay.js').read_text()
print(f'Hall arithmetic: {checks} bounded controls; degree-ten source literal equals the reversed (9,2,2,2) windmill')
