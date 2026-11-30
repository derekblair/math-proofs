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

