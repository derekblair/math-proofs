#!/usr/bin/env python3
from collections import Counter
from pathlib import Path
import json,re
from check_controls import local_graph
from pack_facets import catalogue_rows

def audit(file,pool):
    lines=Path(file).read_text().splitlines()
    rows=[]
    for l in lines:
        m=re.fullmatch(r'group (\d+) size (\d+) group alignments (\d+) exact leaves (\d+) certified skipped leaves (\d+)',l)
        assert m
        rows.append(tuple(map(int,m.groups())))
    c=0
    for x,(j,n,g,a,b) in enumerate(rows):
        assert x==j
        c+=n
        assert g==(j+1)*645120
        assert a+b==645120*(n*c-n*(n-1)//2)
    assert c==pool
    print(file, 'pair-alignments',sum(a+b for j,n,g,a,b in rows),
          'individually checked',sum(a for j,n,g,a,b in rows))
def literal_witness():
    pool=list(catalogue_rows(json.loads(Path('orbit-masks.json').read_text())))
    w=Path('WITNESS680.txt').read_text().split()
    assert w[0:3]==['WITNESS','680','rows'] and w[5]=='perm' and w[13]=='t' and w[15]=='cross'
    i,j=map(int,w[3:5]); p=list(map(int,w[6:13])); t=int(w[14]); C=list(map(int,w[16:]))
    assert sorted(p)==list(range(7)) and 0<=t<128 and len(C)==len(set(C))==72
    def move(x):return sum((1<<p[d]) for d in range(7) if x>>d&1)^t
    def row_edges(k):
        A=pool[k][-1]
        return [(x,x^(1<<d)) for x in range(128) for d in range(7)
                if not x>>d&1 and A[x]>>d&1]
    T=set(row_edges(i))|{tuple(sorted((move(x)+128,move(y)+128))) for x,y in row_edges(j)}
    T.update((x,x+128) for x in C)
    E,Q=local_graph(8)
    assert len(T)==680 and T<=set(E) and all(not(z<=T) for z in Q)
    print('literal catalogue witness:', i,j,'edges',len(T),'square histogram',dict(Counter(len(T&z) for z in Q)))
if __name__=='__main__':
    audit('CLUSTER-604.log',604)
    audit('CLUSTER-CATALOGUE-681.log',180)
    literal_witness()
