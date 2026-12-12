import itertools as it, json
from pathlib import Path

P=tuple(it.permutations(range(3)))
E=tuple((a,b) for a in range(9) for b in range(a+1,9) if a//3!=b//3)
pairs=(((0,1),(2,3)),((0,2),(1,3)),((0,3),(1,2)))
all_colors=set(range(4))

def packet(mask):
    ids=[i for i in range(27) if mask>>i&1]
    out=set()
    def rec(seq, rem):
        k=len(seq)
        if not rem:
            rows=tuple(sorted(tuple(sorted(seq[3*r:3*r+3])) for r in range(3)))
            cols=tuple(sorted(tuple(sorted(seq[c::3])) for c in range(3)))
            out.add((rows,cols))
            return
        for i in rem:
            if all(not set(E[i]).intersection(E[j]) for t,j in enumerate(seq)
                   if t//3==k//3 or t%3==k%3):
                rec(seq+[i],tuple(j for j in rem if j!=i))
    rec([],tuple(ids))
    return sorted(out)

literals=set(s for s in it.product(P,repeat=3)
             if all(len({s[t][x] for t in range(3)})==3 for x in range(3)))
affine={(a,b,c):tuple(tuple((a*x+b*t+c)%3 for x in range(3)) for t in range(3))
        for a,b,c in it.product((1,2),(1,2),range(3))}
assert literals==set(affine.values()) and len(literals)==12

def slot_rows(x):
    z=[tuple(sorted(set(range(9))-set(v for i in block for v in E[i])))
       for block in x]
    assert all(len(r)==3 for r in z)
    return z

def bit(z,p,x):
    return 1<<(12*z+3*p+x)

def candidates(rows, p, q, use_affine):
    maps=affine.values() if use_affine else literals
    out={}
    for sc in maps:
        for f in it.product(P,repeat=3):
            tag=set()
            lines=[]
            for t in range(3):
                for z,x in zip(rows[t],f[t]):
                    y=sc[t][x]
                    tag.add(bit(z,p,x));tag.add(bit(z,q,y))
                    lines.append((z,t,x,y))
            if len(tag)==18:
                out[(p,q,tuple(lines))]=sum(tag)
    return out

def solve(options, mask=0):
    if not options: return []
    v=[[(k,m) for k,m in cand if mask&m==0] for cand in options]
    j=min(range(len(v)),key=lambda i:len(v[i]))
    rem=v[:j]+v[j+1:]
    for k,m in v[j]:
        z=solve(rem,mask|m)
        if z is not None:return [(k,m)]+z
    return None

sample=json.loads(Path('TWO-ZERO.json').read_text())['example']['packets']
total=0
bound=0
all_sets=0
for parts in it.product(*(packet(x) for x in sample)):
    opts=[]
    scheduled=[[0]*4 for _ in range(9)]
    for typ,tables in zip(pairs,parts):
        for side,cells in zip(typ,tables):
            p,q=sorted(all_colors-set(side))
            rows=slot_rows(cells)
            for rr in rows:
                for z in rr:scheduled[z][p]+=1;scheduled[z][q]+=1
            c0=candidates(rows,p,q,False)
            c1=candidates(rows,p,q,True)
            assert c0==c1
            opts.append(list(c1.items()))
            all_sets+=len(c1)
    assert scheduled==[[3]*4 for _ in range(9)]
    w=solve(opts)
    if w is not None:
        all_bits=0
        for _,b in w:
            assert all_bits&b==0
            all_bits|=b
        assert all_bits==(1<<108)-1
        coeff={}
        for (p,q,lines),_ in w:
            possible=[(a,b,c) for a,b,c in affine
                      if all(y==(a*x+b*t+c)%3 for z,t,x,y in lines)]
            assert len(possible)==1
            coeff[p,q]=possible[0]
        scales={0:1}
        shifts={0:0}
        for p in range(1,4):
            a,b,c=coeff[0,p]
            scales[p]=a
            shifts[p]=(-a*c)%3
        used=[[[] for _ in range(4)] for _ in range(9)]
        for (p,q,lines),_ in w:
            ap,bp,cp=coeff[p,q]
            a=(scales[q]*ap*scales[p])%3
            b=(scales[q]*bp)%3
            c=(scales[q]*cp+shifts[q]-a*shifts[p])%3
            assert a!=0 and b!=0
            if p==0: assert a==1 and c==0
            rows=[[] for _ in range(3)]
            for z,t,op,oq in lines:
                t1=(scales[p]*op+shifts[p])%3
                t2=(scales[q]*oq+shifts[q])%3
                assert t2==(a*t1+b*t+c)%3
                rows[t].append(t1)
                used[z][p].append(t1); used[z][q].append(t2)
            assert all(sum(r)%3==0 and r[0]!=r[1] for r in rows)
        assert all(sum(r)%3==0 and r[0]!=r[1] for row in used for r in row)
        bound+=1
    total+=1
print('literal partial configurations',total,'aggregate local candidate sets',all_sets,'one-zero extensions and star gauges verified',bound)
assert total==8
