#!/usr/bin/env python3
"""Replay the original 0.247 branching transcript into closed affine trees."""
import argparse
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import product
from math import lcm
from pathlib import Path
import sys

# Certificate index convention is identical to emit_intbox.py: each
# successful call appends in call order, including abandoned previews.
BATCH = 64

def row_int(r):
    D=lcm(*(x.denominator for x in r))
    return tuple(int(x*D) for x in r)

def row_lean(r):
    return '⟨'+', '.join(map(str,r))+'⟩'

@dataclass
class Leaf:
    index:int

@dataclass
class Cut:
    r:tuple
    lo:object
    hi:object

@dataclass
class Choice:
    options:list

class Replay:
    def __init__(self, ctx):
        self.__dict__.update({k:v for k,v in ctx.items() if k not in {"inf","recurse"}})
        self.p=0
        self.witness_rows=[]
        self.margins=[]
        self.calls=0
    def lookup(self, rows):
        sparse=self.transcript[self.p]
        self.p+=1
        if sparse is None:return None
        src=[(F(val),rows[i]) for i,val in sparse]
        assert all(w>0 for w,_ in src)
        coeff=[sum(w*r[j] for w,r in src) for j in range(7)]
        q=sum(min(0,u) for u in coeff[:6])+coeff[6]
        assert q>0
        self.margins.append(q)
        self.witness_rows.append(tuple(row_int(r) for _,r in src))
        return Leaf(len(self.witness_rows)-1)
    def bounds(self,ranges):
        return tuple(v for t,(lo,hi) in zip((self.a,self.b,self.c),ranges)
                     for v in (self.ge(t,lo),self.sub(t,self.C(hi))))
    def recurse(self,base,ranges,depth=0):
        assert depth<=27
        self.calls+=1
        context=base+self.bounds(ranges)
        direct=self.lookup(context)
        if direct is not None:return direct
        opts4=self.opts(4,self.h_upper(self.b,ranges[0],ranges[1]))
        opts5=self.opts(5,self.h_upper(self.c,ranges[0],ranges[2]))
        p4=[(r,self.lookup(context+(r,))) for r in opts4]
        R4=[r for r,k in p4 if k is None]
        if not R4:return Choice([((row_int(r),),k) for r,k in p4])
        p5=[(r,self.lookup(context+(r,))) for r in opts5]
        R5=[r for r,k in p5 if k is None]
        if not R5:return Choice([((row_int(r),),k) for r,k in p5])
        done={}
        for i,j in product(R4,R5):
            pair=self.lookup(context+(i,j))
            if pair is None:break
            done[i,j]=pair
        else:
            def for4(i):
                return Choice([((row_int(j),),cert if cert is not None else done[i,j])
                               for j,cert in p5])
            return Choice([((row_int(i),),cert if cert is not None else for4(i))
                           for i,cert in p4])
        k=max(range(3),key=lambda i:ranges[i][1]-ranges[i][0])
        lo,hi=ranges[k]
        b=(lo+hi)/2
        c=row_int(self.sub((self.a,self.b,self.c)[k],self.C(b)))
        subtrees=[self.recurse(base,ranges[:k]+(child,)+ranges[k+1:],depth+1)
                   for child in ((lo,b),(b,hi))]
        return Cut(c,*subtrees)
    def roots(self):
        ans=[]
        rng=((F(0),F(2,3)),(F(0),F(1,2)),(F(0),F(2,5)))
        for i,j in product(range(3),repeat=2):
            if i>j:continue
            u,v=self.X[i],self.X[3+j]
            last=tuple(self.sub(w,u) for w in self.X[:3] if w!=u)+tuple(self.sub(w,v) for w in self.X[3:] if w!=v)
            modfail=[(self.ge(self.sub(self.sub(self.m,u),v),self.R),),
              (self.ge(self.add(self.m,self.mul(-1,self.W[0]),self.mul(i+2,u)),self.R),
               self.ge(self.add(self.m,self.mul(-1,self.W[1]),self.mul(j+2,v)),self.R))]
            for q,branch in enumerate(modfail):
                fixed=self.BASE+last+branch
                tree=self.recurse(fixed,rng)
                path=tuple(map(row_int,fixed+self.bounds(rng)))
                used=set()
                depth=self.validate(tree,path,used)
                ans.append(((i,j,q),path,tree,depth,used))
        assert self.p==len(self.transcript)==2515
        assert len(self.witness_rows)==1650 and self.calls==58
        return ans
    def validate(self,t,path,used):
        if isinstance(t,Leaf):
            assert set(self.witness_rows[t.index])<=set(path)
            used.add(t.index)
            return 1
        if isinstance(t,Cut):
            return 1+max(self.validate(t.lo,(t.r,)+path,used),
                         self.validate(t.hi,(tuple(-x for x in t.r),)+path,used))
        assert isinstance(t,Choice)
        assert t.options
        return 1+max(self.validate(t,r+path,used) for r,t in t.options)

def tree_lean(tree,indent=2):
    if isinstance(tree,Leaf):
        b,k=divmod(tree.index,BATCH)
        return f'.leaf ((IntBatch{b:03d}.payload[{k}]?).getD [])'
    sp=' '*indent
    if isinstance(tree,Cut):
        return ('.cut '+row_lean(tree.r)+'\n'+sp+'('+tree_lean(tree.lo,indent+2)+')\n'+sp
                +'('+tree_lean(tree.hi,indent+2)+')')
    return '.choose [\n'+',\n'.join(sp+'(['+', '.join(map(row_lean,rs))+'], '
                 +tree_lean(t,indent+2)+')' for rs,t in tree.options)+'\n'+sp[:-2]+']'

def write_module(path, name, base, tree, depth, used):
    modules=sorted({i//BATCH for i in used})
    imports=''.join(f'import Mathproofs.Cubefull.IntBatch{i:03d}\n' for i in modules)
    serialized=tree_lean(tree)
    rows=', '.join(map(row_lean,base))
    path.write_text('import Mathproofs.Cubefull.IntTree\n'+imports+f'''
namespace CubefullSearch.IntBox.{name}

def rootRows : Rows := [{rows}]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
def payload : IntTree :=
  {serialized}

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem checked : checkTree {depth} payload rootRows = true := by decide +kernel

theorem certified (x : Fin 6 → ℚ)
    (hx : ∀ j, 0 ≤ x j ∧ x j ≤ 1)
    (hp : holds rootRows x) (hr : required {depth} payload x) : False :=
  tree_sound {depth} payload rootRows x checked hx hp hr

end CubefullSearch.IntBox.{name}

#print axioms CubefullSearch.IntBox.{name}.certified
''')

def main():
    p=argparse.ArgumentParser()
    p.add_argument('verifier',type=Path)
    p.add_argument('transcript',type=Path)
    p.add_argument('out',type=Path)
    a=p.parse_args()
    # Read the arithmetic declarations of the explicitly provided verifier;
    # do not execute its original top-level traversal.
    data=a.verifier.read_text()
    prefix=data[:data.index("if __name__=='__main__':")]
    old=sys.argv
    try:
        sys.argv=[str(a.verifier),'--read',str(a.transcript)]
        ctx={'__name__':'_tree_emit'}
        exec(compile(prefix,str(a.verifier),'exec'),ctx)
    finally:
        sys.argv=old
    run=Replay(ctx)
    roots=run.roots()
    a.out.mkdir(parents=True,exist_ok=True)
    for k,(iden,path,t,d,used) in enumerate(roots):
        name=f'IntCover{k:02d}'
        write_module(a.out/(name+'.lean'),name,path,t,d,used)
        print(name,iden,'fuel',d,'pruning payloads',len(used))
    print('verified path membership for',sum(len(e[-1]) for e in roots),
          'used payloads from',len(run.witness_rows),'exact prunes;',run.calls,'cell visits')

if __name__=='__main__':main()
