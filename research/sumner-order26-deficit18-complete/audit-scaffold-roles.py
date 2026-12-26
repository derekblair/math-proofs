from pathlib import Path
from itertools import combinations
import re
S=Path('final-scaffolds.cpp').read_text()
rs=[(x.split(chr(34))[1],x.split(chr(34))[2]) for x in S.splitlines() if x.startswith("{" + chr(34) + "16[")]
assert len(rs)==7
def parse(s):
    m=re.match(r'\d+',s)
    n=int(m.group())
    k=len(m.group())
    arr=[]
    if s[k:k+1]=="[":
        k+=1
        while True:
            a,h=parse(s[k:]);arr.append(a);k+=h
            if s[k]=="]": k+=1;break
            assert s[k]==","
            k+=1
    return (n,arr),k
def canon(arcs,v):
    return (int(v==8),tuple(sorted(canon(arcs,w) for u,w in arcs if u==v)))
def head(node):
    n,children=node
    if n==10:
        assert not children
    if n not in (1,10):
        assert children and sum(int(w[0]==1) for w in children)<len(children)
        assert n>=sum(w[0] for w in children)+1
    return (int(n==10),tuple(sorted(head(x) for x in children)))
def marked(root):
    n,c=root
    return int(n==10)+sum(map(marked,c))
for sig,pat in rs:
    T,i=parse(sig)
    E=[tuple(map(int,e)) for e in re.findall(r'\{(\d+),(\d+)\}',pat)]
    assert i==len(sig) and T[0]==16 and marked(T)==1
    assert len(E)==8
    assert sorted(v for _,v in E)==list(range(1,9))
    assert (0,1) in E and (0,2) in E and not any(u==2 for u,v in E)
    assert canon(E,0)==(0,tuple(sorted(((0,()),head(T)))))
    print(sig,'role-tree-ok')
vals=[]
for h in range(10):
    p=(39+h+1)//2-min(h,6)-9
    vals.append(p)
assert min(vals)==8
r=[(39+b+1)//2-b for b in range(9)]
assert min(r)==16
print('median bounds',vals,r)
