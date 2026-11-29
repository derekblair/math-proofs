from itertools import combinations
rows=tests=0
for n in range(2,10):
    for w in (0,1):
        def step(v,c):
            s,i,j=v; d=1-2*s
            if c==1:
                q,i=divmod(i+d,n)
                j^=(q*w)%2
            if c==2:j^=1
            return 1-s,i,j
        for L in (2,4,8,16):
            if 3*L-1>4*n:continue
            tests+=1
            roots={}
            def visit(v,depth,visited):
                if depth==L:
                    I=visited-{v,(0,0,0)}
                    tails=roots.setdefault(v,[])
                    assert not any(not (I&A or I&B or A&B) for A,B in combinations(tails,2))
                    tails.append(I)
                    return
                for c in range(3):
                    z=step(v,c)
                    if z not in visited:visit(z,depth+1,visited|{z})
            visit((0,0,0),0,{(0,0,0)})
        rows+=1
assert rows==16
print("PASS",rows,"period/twist types,",tests,"exhaustive feasible dyadic lengths")
