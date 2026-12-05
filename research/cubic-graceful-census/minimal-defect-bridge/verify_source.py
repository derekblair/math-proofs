"""Regenerate and literally check complete stated batches from pinned geng."""
from itertools import combinations_with_replacement, product
from functools import lru_cache
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import subprocess
import sys
MODE=sys.argv[2] if len(sys.argv)>2 else "all"
if MODE not in {"all","small","medium","equal","diagonal"}:
    raise ValueError(MODE)
def catalog(n):
    m=(3*n-1)//2
    return subprocess.check_output([sys.argv[1],"-q","-c","-d2","-D3",str(n),f"{m}:{m}"],text=True).splitlines()
cats={n:catalog(n) for n in range(5,16,2)}
assert tuple(map(len,cats.values()))==(1,4,19,114,839,7618)
@lru_cache(None)
def side(s):
    n=ord(s[0])-63
    pairs=[(u,v) for v in range(n) for u in range(v)]
    edges=tuple((u,v) for i,(u,v) in enumerate(pairs) if (ord(s[1+i//6])-63)>>(5-i%6)&1)
    degree=[sum(i in e for e in edges) for i in range(n)]
    assert sorted(degree)==[2]+[3]*(n-1)
    root=degree.index(2)
    return n,edges,root
@lru_cache(None)
def cut(s):
    n,edges,_=side(s)
    return max(sum(((m>>a)^(m>>b))&1 for a,b in edges) for m in range(1<<(n-1)))
def verify(a,b,labels):
    n,A,r=side(a); m,B,s=side(b); K=cut(b)
    M=len(A)+len(B)+1; t=M-K
    assert len(labels)==len(set(labels))==n+m and min(labels)==0 and max(labels)==M
    assert abs(labels[r]-labels[n+s])==t
    lo={abs(labels[u]-labels[v]) for u,v in A}
    hi={abs(labels[u+n]-labels[v+n]) for u,v in B}
    assert len(lo)==len(A) and len(hi)==len(B)
    assert max(lo)<t and set(range(t+1,M+1))<=hi
    assert lo|hi|{t}==set(range(1,M+1))
def pairs_with_sum(total):
    rows=[]
    for m in range(5,total//2+1,2):
        n=total-m
        pairs=combinations_with_replacement(cats[n],2) if m==n else product(cats[n],cats[m])
        rows.extend(pairs)
    return rows
blocks={
    "small":(1709,[s for n in range(10,19,2) for s in pairs_with_sum(n)]),
    "medium":(13140,pairs_with_sum(20)),
    "equal":(6555,list(combinations_with_replacement(cats[11],2))),
    "diagonal":(839,[(x,x) for x in cats[13]]),
}
def encode(n, edges):
    bits=[int((i,j) in edges) for j in range(n) for i in range(j)]
    bits += [0]*(-len(bits)%6)
    return chr(n+63)+''.join(chr(63+sum(z<<(5-j) for j,z in enumerate(bits[i:i+6])))
                             for i in range(0,len(bits),6))
def verify_original_medium(rows):
    # Original robust general solver uses the higher-spectrum (small) side first.
    lines=[]
    for a,b in rows:
        n,A,r=side(a); m,B,s=side(b); K=cut(b)
        M=len(A)+len(B)+1; t=M-K
        g=encode(n+m,set(B)|{(u+m,v+m) for u,v in A}|{(s,r+m)})
        lines.append(f"{g} {m} {s} {r+m} 0 {t} {b} {a}")
    with ThreadPoolExecutor(max_workers=8) as pool:
        def run(shard):
            rr,tt=rows[shard::8],lines[shard::8]
            p=subprocess.run([str(Path("search").resolve()),"550000","1"],
                input="\n".join(tt)+"\n",text=True,capture_output=True,check=True)
            for (a,b),line,sent in zip(rr,p.stdout.splitlines(),tt,strict=True):
                prefix,ans=line.split(" | ")
                assert prefix==sent,(prefix,sent)
                status,*label=ans.split()
                assert status.startswith("1:yes:"),line
                m=side(b)[0]; label=list(map(int,label))
                verify(a,b,label[m:]+label[:m])
        list(pool.map(run,range(8)))
for name,(expected,rows) in blocks.items():
    if MODE not in {name,"all"}:continue
    assert len(rows)==expected and len(set(rows))==expected
    if name == "medium":
        verify_original_medium(rows)
    else:
        p=subprocess.run([str(Path("batch").resolve())],input="".join(f"{a} {b}\n" for a,b in rows),
                         text=True,capture_output=True,check=True)
        for (a,b),row in zip(rows,p.stdout.splitlines(),strict=True):
            s,t,status,hi,lo,keys,*labels=row.split()
            assert (a,b)==(s,t) and status=="yes", row
            verify(a,b,list(map(int,labels)))
    print(f"PASS {name}: {expected} distinct literal certificates",flush=True)
