#!/usr/bin/env python3
"""Exact typed noflow decision algorithm; bounded runs explicitly return UNKNOWN."""
from argparse import ArgumentParser
from collections import defaultdict
from dataclasses import dataclass, field
from itertools import combinations_with_replacement
from functools import lru_cache

@dataclass(frozen=True)
class State:
    marks: int
    loads: int
    cuts: tuple
    height: int
    tree: object = field(compare=False, hash=False, repr=False)

def bits(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m^=b

class Unknown(Exception): pass

class Model:
    def __init__(self,k,budget,maxrows):
        self.k=k;self.all=(1<<k)-1;self.r=k-1;self.rmask=(1<<self.r)-1
        self.n=1<<(2*self.r);self.pairs=[a^b for a in (1<<j for j in range(k)) for b in (1<<j for j in range(k)) if a<b]
        self.L=[];self.R=[];self.T=[]
        for x in range(self.n):
            p,v=divmod(x,1<<self.r)
            self.L.append((v<<self.r)|p)
            self.R.append((v<<self.r)|(p^v))
            self.T.append((p<<self.r)|(p^v))
        self.nops=0;self.nadds=0;self.budget=budget;self.maxrows=maxrows
        self.forms=defaultdict(int)

    def tick(self,ctx,add=False):
        if add:self.nadds+=1
        else:self.nops+=1
        if (self.budget and self.nops>self.budget) or (self.maxrows and self.nadds>self.maxrows):
            raise Unknown((ctx,self.nops,self.nadds))

    def leaf(self,m):
        x=1<<m
        q=tuple(((1,0) if (s & x) else (0,1)) for s in range(1,self.rmask+1))
        return State(x,1<<(x&self.rmask),q,0,m)

    @lru_cache(maxsize=100000)
    def lift(self,f,mode):
        P=[self.L,self.R,self.T][mode]
        q=0
        for x in bits(f):q|=1<<P[x]
        return q

    @lru_cache(maxsize=250000)
    def colors(self,a,b):
        if a>b:return self.colors(b,a)
        q=0
        for x in bits(self.lift(a,0)):
            for y in bits(self.lift(b,1)):q|=1<<(x^y)
        return q | self.lift(q,2)

    @lru_cache(maxsize=100000)
    def hasPeriod(self,f,s):
        for e in self.pairs:
            if (e&s)!=e:continue
            d=e&self.rmask
            if all((f>>(x^d)&1) and (f>>(x^(d<<self.r))&1) for x in bits(f)):
                return True
        return False

    def fork(self,a,b,cap,tag,height=0,unary=False):
        self.tick(tag);q=a.marks|b.marks
        F=self.colors(a.loads,b.loads)
        if self.hasPeriod(F,q):return None
        if cap==2 and unary:
            # A is a full carried child; only the support of B is needed.
            assert a.marks==self.all
            c=tuple((1 if x==1 and not (m & b.marks) else 2,
                     1 if y==1 and not ((self.all^m) & b.marks) else 2)
                    for m,(x,y) in enumerate(a.cuts,1))
        else:
            c=tuple((min(cap,x+u,1+y+v),min(cap,y+v,1+x+u))
                    for (x,y),(u,v) in zip(a.cuts,b.cuts))
        return State(q,F,c,height,(a.tree,b.tree))

    @staticmethod
    def clipped(a,cap):
        return State(a.marks,a.loads,tuple((min(cap,x),min(cap,y)) for x,y in a.cuts),a.height,a.tree)

    def geometricCutRobust(self,a,b,cc=None):
        if cc is None:
            return all(x+u>=4 and y+v>=4 for (x,y),(u,v) in zip(a.cuts,b.cuts))
        return all(x+u+w>=4 and y+v+z>=4 for (x,y),(u,v),(w,z) in zip(a.cuts,b.cuts,cc.cuts))

    def emit(self,message):
        print(message,"ops",self.nops,"accepted ever",self.nadds,flush=True)

class Basis:
    def __init__(self,model,tag):
        self.model=model;self.tag=tag;self.hist=[];self.active=set();self.markbits=defaultdict(int)
        self.has=[0]*model.n
        self.heightlo=[0]*4
        self.cutlo=[[[0]*6 for _ in range(2)] for _ in range(model.rmask)]
        self.full=(1<<model.n)-1

    @staticmethod
    def dom(x,y):
        assert x.marks==y.marks
        return x.height<=y.height and not (x.loads & ~y.loads) and all(a>=c and b>=d for (a,b),(c,d) in zip(x.cuts,y.cuts))

    def add(self,s):
        if s is None:return
        on=self.markbits[s.marks]
        can=on & self.heightlo[s.height]
        if can:
            for i,(a,b) in enumerate(s.cuts):
                can&=~(self.cutlo[i][0][a]|self.cutlo[i][1][b])
                if not can:break
        if can:
            for x in bits(self.full ^ s.loads):
                can&=~self.has[x]
                if not can:break
        if can:return

        dead=on
        if s.height:dead&=~self.heightlo[s.height-1]
        if dead:
            for x in bits(s.loads):
                dead&=self.has[x]
                if not dead:break
        if dead:
            for i,(a,b) in enumerate(s.cuts):
                dead&=self.cutlo[i][0][a+1]&self.cutlo[i][1][b+1]
                if not dead:break
        for j in bits(dead):self.active.remove(self.hist[j])

        self.model.tick(self.tag,add=True)
        q=1<<len(self.hist)
        self.active.add(s);self.hist.append(s)
        self.markbits[s.marks]=(on^dead)|q
        for x in bits(s.loads):self.has[x]|=q
        for h in range(s.height,4):self.heightlo[h]|=q
        for i,c in enumerate(s.cuts):
            for side in range(2):
                for r in range(c[side]+1,6):self.cutlo[i][side][r]|=q

def proper_catalogue(M):
    C=Basis(M,"proper")
    for i in range(M.k):C.add(M.leaf(i))
    i=0
    while i<len(C.hist):
        a=C.hist[i]
        if a in C.active:
            for b in C.hist[:i+1]:
                if b in C.active and a.marks|b.marks!=M.all:
                    C.add(M.fork(a,b,4,"proper-fork"))
        i+=1
    M.emit(("proper cap4 complete",len(C.active)))
    return C

def reduce_cap(M,original,c):
    D=Basis(M,("proper-cap",c))
    for a in sorted(original.active,key=lambda q:(q.marks,q.loads,q.cuts)):
        D.add(M.clipped(a,c))
    return sorted(D.active,key=lambda q:(q.marks,q.loads,q.cuts))

def full_catalogue(M,proper,cap,hmax):
    # Terminal full arm: either both children proper, only one child full, or both full.
    inputs=reduce_cap(M,proper,cap)
    if cap==2:
        unary=reduce_cap(M,proper,0) # cap2 update uses no off-arm cut information
    else:
        unary=reduce_cap(M,proper,2)
    D=Basis(M,("full",cap,hmax))
    for a,b in combinations_with_replacement(inputs,2):
        if a.marks|b.marks==M.all:
            D.add(M.fork(a,b,cap,"first-full"))
    i=0
    while i<len(D.hist):
        a=D.hist[i]
        if a in D.active:
            for b in unary:
                D.add(M.fork(a,b,cap,"unary",a.height,True))
            if hmax>0 and a.height<hmax:
                for b in D.hist[:i+1]:
                    if b in D.active and b.height<hmax:
                        D.add(M.fork(a,b,cap,"binary",1+max(a.height,b.height)))
        i+=1
    M.emit(("full complete",cap,hmax,len(D.active)))
    return D

def state_list(C):
    return sorted(C.active,key=lambda a:(a.marks,a.height,a.loads,a.cuts))

class IndexedTerminal:
    """Exact noflow queries by intersecting complements of forbidden features."""
    def __init__(self,M,C):
        self.rows=state_list(C); self.universe=(1<<len(self.rows))-1
        self.col=[0]*M.n
        self.absent=[0]*M.k
        self.low=[[[0]*5 for _ in range(2)] for _ in range(M.rmask)]
        for i,a in enumerate(self.rows):
            w=1<<i
            for x in bits(a.loads):self.col[x]|=w
            for j in bits(M.all^a.marks):self.absent[j]|=w
            for x,c in enumerate(a.cuts):
                for side in range(2):
                    for r in range(c[side]+1,5):
                        self.low[x][side][r]|=w
        self.colrank=sorted(range(M.n),key=lambda i:self.col[i].bit_count(),reverse=True)
    def query(self,loads,need_marks,cut_min):
        can=self.universe
        for k in bits(need_marks):
            can&=~self.absent[k]
        for j,(r0,r1) in enumerate(cut_min):
            if r0>0:can&=~self.low[j][0][r0]
            if r1>0:can&=~self.low[j][1][r1]
            if not can:return None
        for b in self.colrank:
            if loads>>b&1:
                can&=~self.col[b]
                if not can:return None
        if can:return self.rows[(can&-can).bit_length()-1]
        return None

def edge_check(M,C):
    z=IndexedTerminal(M,C)
    for b in z.rows:
        M.tick("edge-terminal-index")
        a=z.query(b.loads,0,((4-x,4-y) for x,y in b.cuts))
        if a is not None:return ("edge",a.tree,b.tree)
    return None

def center_check(M,C):
    z=IndexedTerminal(M,C)
    for b,c in combinations_with_replacement(z.rows,2):
        M.tick("center-terminal-index")
        a=z.query(M.colors(b.loads,c.loads),M.all^(b.marks|c.marks),
                  ((4-x-u,4-y-v) for (x,y),(u,v) in zip(b.cuts,c.cuts)))
        if a is not None:return ("center",a.tree,b.tree,c.tree)
    return None

def pack_certificate(k,sets):
    """Canonical JSON-friendly DAG, with two uses of a node as two physical copies."""
    import json
    nodes=[]; key={}
    def add(t):
        q=(-1,t) if isinstance(t,int) else (add(t[0]),add(t[1]))
        if q not in key:key[q]=len(nodes);nodes.append(q)
        return key[q]
    records={}
    for name,S in sets.items():
        records[name]=[
            {"tree":add(s.tree),"marks":s.marks,"loads":hex(s.loads),
             "cuts":s.cuts,"height":s.height}
            for s in state_list(S)
        ]
    return {"k":k,"nodes":nodes,"bases":records}

def report_witness(w):
    import json
    nodes=[];where={}
    def add(t):
        q=(-1,t) if isinstance(t,int) else (add(t[0]),add(t[1]))
        if q not in where:where[q]=len(nodes);nodes.append(q)
        return where[q]
    roots=[add(t) for t in w[1:]]
    print("ACTUAL WITNESS",json.dumps({"mode":w[0],"roots":roots,"nodes":nodes}))

def main():
    p=ArgumentParser(description=__doc__)
    p.add_argument("-k",type=int,default=3,choices=range(2,7))
    p.add_argument("--ops",type=int,default=1000000,help="0 = unbounded")
    p.add_argument("--rows",type=int,default=100000,help="0 = unbounded")
    p.add_argument("--certificate",help="Write full coverage bases to this JSON file only on completed negative decision")
    a=p.parse_args(); M=Model(a.k,a.ops,a.rows)
    try:
        P=proper_catalogue(M)
        r=center_check(M,P)
        if r is not None:report_witness(r);return 10
        M.emit("no-common-edge mode complete")
        E=full_catalogue(M,P,3,0)
        r=edge_check(M,E)
        if r is not None:report_witness(r);return 10
        M.emit("path mode complete")
        # For k=6, h<=3 follows from the verified radius-four common-core theorem.
        # For k<=5 the previously proved k<=5 noflow theorem ensures no genuine
        # counterexample beyond this testing bound either. This CLI does not
        # pretend its k<=5 small controls are an independent de novo proof.
        B=full_catalogue(M,P,2,3)
        r=center_check(M,B)
        if r is not None:report_witness(r);return 10
        if a.certificate:
            import json
            with open(a.certificate,"x",encoding="utf-8") as f:
                json.dump(pack_certificate(a.k,{"proper4":P,"full3":E,"full2":B}),f,sort_keys=True)
                f.write("\n")
        M.emit("TYPED DECISION COMPLETE; NO NOFLOW within the proven terminal types")
        return 0
    except Unknown as e:
        M.emit(("UNKNOWN, budget exceeded",e.args))
        return 3

if __name__=="__main__":
    import sys
    sys.exit(main())
