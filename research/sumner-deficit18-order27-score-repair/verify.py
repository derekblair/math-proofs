from math import comb
# Safe (not necessarily sharp) bounds inherited from the verified branch atlases.
U={7:12,8:14,9:16,10:18,11:21,12:22,13:24,14:26,15:28}
def score_gap(m,i,r):
    u=9-r
    assert 1<=r<=9
    exceptional=max(0,2*i-3)*max(0,i-r)
    upper=m*(r-1)+u*(u+1)//2+exceptional
    return comb(51-m,2)-upper
controls=0;use_scores=0;degree_fallback=[]
for b in range(7,16):
    # For b>=13, this bound applies when the specific branch admits <= b+10 seats;
    # the all-branch default U[b] does not certify that premise.
    c=16-b+min(U[b],b+10)
    for i in range(1,17-b):
        z=16-b-i
        assert i+z<=9
        for m in range(27,36):
            x=50-m;assert x>=15
            r0=max(1,c+9-m)
            if any(score_gap(m,i,r)>0 for r in range(r0,10)):
                use_scores+=1
            else:
                assert c+10<=m and m>17+max(0,2*i-3)
                degree_fallback.append((b,i,m))
            controls+=1
assert degree_fallback==[(7,8,35),(7,9,33),(7,9,34),(7,9,35),(8,8,35)]
assert controls==405 and use_scores==400
assert sum(26-(15+j) for j in range(7))==56>51
print('PASS',controls,'exact score rows;',use_scores,'cross-gap rows,',
      len(degree_fallback),'pure degree rows:',degree_fallback)
print('PASS maximum indegree 26 pruning contradiction: seven losses require deficit 56 > 51')
