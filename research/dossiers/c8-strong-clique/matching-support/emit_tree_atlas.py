from dataclasses import dataclass
from pathlib import Path
import argparse

@dataclass
class Node:
    tag: str
    val: int
    children: tuple=()
    size: int=1

def parse(it,d):
    tag,*args=next(it).split()
    a=list(map(int,args))
    if not d:
        assert tag=='L'
        return Node(tag,4096*a[1]+a[0])
    assert tag in ('C','S')
    ch=tuple(parse(it,d-1) for _ in range(1 if tag=='C' else 2))
    return Node(tag,(a[0]+1) if tag=='C' else 0,ch,1+sum(c.size for c in ch))

def words(t):
    yield t.val
    for x in t.children: yield from words(x)

def decls(k,i,g,es,node,limit):
    ctr=0; shards=0
    def rec(g,es,node):
        nonlocal ctr,shards
        name=f'pack{k}_{i}_{ctr}'
        ctr+=1
        goal=f'Certifies supportBank{k} {g} {es}'
        if node.size<=limit:
            shards+=1
            code=list(words(node))
            print(f'theorem {name} : {goal} := certifiedTreePacked supportTree tree_valid _ _')
            print('  [')
            for t in range(0,len(code),20):
                print('    '+','.join(map(str,code[t:t+20]))+(',' if t+20<len(code) else ''))
            print('  ] (by decide +kernel)')
        else:
            a=rec(g,es[1:],node.children[0])
            if node.tag=='C':
                proof=f'certifiedCycle {node.val-1} (by decide +kernel) {a}'
            else:
                (u,v)=es[0]
                gn=g.copy()
                gn[u]|=1<<v
                gn[v]|=1<<u
                b=rec(gn,es[1:],node.children[1])
                proof=f'certifiedSplit {a} {b}'
            print(f'theorem {name} : {goal} := {proof}')
        return name
    rec(g,es,node)
    print(f'theorem support{k}ShardedCase{i} : Certifies supportBank{k} bank{k}[{i}]! (missingEdges bank{k}[{i}]!) := pack{k}_{i}_0')
    print(f'#print axioms support{k}ShardedCase{i}')
    return ctr,shards,node.size

def read_seed(k, path):
    return [list(map(int,t.split()))[1:] for t in Path(path).read_text().splitlines() if t.startswith(f'{k} ')]

def read_charts(k, path):
    return [list(map(int,t.split(';')[0].split()[2:])) for t in Path(path).read_text().splitlines()]

p=argparse.ArgumentParser()
p.add_argument('k',type=int)
p.add_argument('roots',type=int,nargs='*')
p.add_argument('--limit',type=int,default=400)
p.add_argument('--without-bank',action='store_true')
p.add_argument('--seeds',required=True)
p.add_argument('--charts',required=True)
p.add_argument('--cert',required=True)
a=p.parse_args()
g0=read_seed(a.k,a.seeds)
banks=read_charts(a.k,a.charts)
it=iter(Path(a.cert).read_text().splitlines())
chosen=a.roots or list(range(len(g0)))
print('namespace C8Skeleton\nset_option maxHeartbeats 0\nset_option maxRecDepth 50000')
if not a.without_bank:
    def make_tree(rows):
        if len(rows)==1: return f'(ChartTree.leaf {rows[0]})'
        mid=len(rows)//2
        return f'(ChartTree.fork {mid} {make_tree(rows[:mid])} {make_tree(rows[mid:])})'
    print(f'def supportTree : ChartTree := {make_tree(banks)}')
    print('theorem tree_valid : supportTree.valid = true := by decide +kernel')
    print(f'def supportBank{a.k} : List Graph := supportTree.rows')
for i,g in enumerate(g0):
    assert next(it).split()==['B',str(i)]
    es=[(x,y) for x in range(2*a.k) for y in range(x+1,2*a.k) if not ((g[x]>>y)&1)]
    node=parse(it,len(es))
    if i in chosen:
        print('-- obligations/shards/nodes: ',decls(a.k,i,g,es,node,a.limit))
assert next(it,None) is None
print('end C8Skeleton')
