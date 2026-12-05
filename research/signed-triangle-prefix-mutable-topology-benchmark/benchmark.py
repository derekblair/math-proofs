#!/usr/bin/env python3
"""Deterministic exact arithmetic comparison; no timing claims."""
from argparse import ArgumentParser
from collections import Counter,defaultdict
from heapq import heapify,heappop,heappush
from itertools import combinations
from bisect import bisect_left
import json

def edge(u,v): return (u,v) if u<v else (v,u)

class Meter:
    def __init__(self):self.c=Counter()
    def add(self,x,y):self.c['adds']+=1;return x+y
    def mul(self,x,y):self.c['muls']+=1;return x*y
    def get(self,a,k,default=None):self.c['probes']+=1;return a.get(k,default)
    def has(self,a,k):self.c['probes']+=1;return k in a
    def bisect(self,a,k):
        l=0;r=len(a)
        while l<r:
            m=(l+r)//2;self.c['bisect_comparisons']+=1
            if a[m]<k:l=m+1
            else:r=m
        return l
    def dot(self,a,b):
        c=0
        for w,x in a.items():
            y=self.get(b,w)
            if y is not None:c=self.add(c,self.mul(x,y))
        return c
    def result(self):
        return {k:self.c[k] for k in ('adds','muls','probes','bisect_comparisons','heap_pops','heap_pushes','cache_hits','invalidations','triangles','range_routes')}

def rows(n,G):
    A=[{} for _ in range(n)]
    for (u,v),x in G.items():
        if x:A[u][v]=A[v][u]=x
    return A

def replay(n,G,E,memo):
    op=Meter();A=rows(n,G);out=[];cache={};incident=[set() for _ in range(n)]
    if memo:
        for u,v,d in E:
            if d:incident[u].add(edge(u,v));incident[v].add(edge(u,v))
    for u,v,d in E:
        if not d:out.append(0);continue
        e=edge(u,v);c=op.get(cache,e) if memo else None
        if c is None:
            a,b=A[u],A[v]
            if len(a)>len(b):a,b=b,a
            c=op.dot(a,b)
            if memo:cache[e]=c
        else:op.c['cache_hits']+=1
        out.append(op.mul(d,c))
        w=op.add(op.get(A[u],v,0),d)
        if w:A[u][v]=A[v][u]=w
        else:del A[u][v];del A[v][u]
        if memo:
            for z in (u,v):
                for other in incident[z]:
                    if other!=e:
                        op.c['invalidations']+=1;cache.pop(other,None)
    return out,op.result()

def orient(n,Q,op):
    g=[set() for _ in range(n)]
    for u,v in Q:g[u].add(v);g[v].add(u)
    h=[(len(s),u) for u,s in enumerate(g)];heapify(h)
    gone=[False]*n;out=[set() for _ in range(n)];ins=[[] for _ in range(n)];d=0
    while h:
        k,u=heappop(h);op.c['heap_pops']+=1
        if gone[u] or len(g[u])!=k:continue
        gone[u]=True;out[u]=g[u];d=max(d,k)
        for v in g[u]:
            g[v].remove(u);ins[v].append(u);heappush(h,(len(g[v]),v));op.c['heap_pushes']+=1
    return out,ins,d

def topology(n,G,E):
    op=Meter();ts=defaultdict(list)
    for i,(u,v,d) in enumerate(E):
        if d:ts[edge(u,v)].append(i)
    Q=set(ts);A={e:x for e,x in G.items() if x and e not in Q}
    r=rows(n,A);out,ins,d=orient(n,Q,op)
    vals={e:[G.get(e,0)] for e in Q}
    for e,indices in ts.items():
        for i in indices:vals[e].append(op.add(vals[e][-1],E[i][2]))
    dif={e:[0]*(1+len(t)) for e,t in ts.items()}
    def ran(e,a,b,p):
        dif[e][a]=op.add(dif[e][a],p);dif[e][b]=op.add(dif[e][b],-p)
    for u,oo in enumerate(out):
        for v in oo:
            e=edge(u,v);ran(e,0,len(ts[e]),op.dot(r[u],r[v]))
    def triangle(u,v,w):
        op.c['triangles']+=1
        es=(edge(u,v),edge(u,w),edge(v,w))
        for e in es:
            T=op.get(ts,e)
            if not T:continue
            a,b=(f for f in es if f!=e)
            ta=op.get(ts,a,());tb=op.get(ts,b,())
            va=op.get(vals,a);vb=op.get(vals,b)
            wa=op.get(A,a) if va is None else None
            wb=op.get(A,b) if vb is None else None
            def coeff(i):
                return op.mul(wa if va is None else va[op.bisect(ta,i)],
                              wb if vb is None else vb[op.bisect(tb,i)])
            if len(T)<=1+len(ta)+len(tb):
                for j,i in enumerate(T):ran(e,j,j+1,coeff(i))
            else:
                op.c['range_routes']+=1
                # Enumerating the constant spans; two sorted lists could be merged.
                cuts=sorted([*ta,*tb])
                for l,h in zip([0]+[i+1 for i in cuts],cuts+[len(E)]):
                    if l>h:continue
                    j,k=op.bisect(T,l),op.bisect(T,h+1)
                    if j<k:ran(e,j,k,coeff(l))
    for w,oo in enumerate(out):
        for u,v in combinations(oo,2):
            e=edge(u,v)
            if op.has(A,e) or op.has(Q,e):triangle(u,v,w)
        for u in ins[w]:
            for v in oo:
                if op.has(A,edge(u,v)):triangle(u,v,w)
    for u,v in A:
        a,b=out[u],out[v]
        if len(a)>len(b):a,b=b,a
        for w in a:
            if op.has(b,w):triangle(u,v,w)
    result=[0]*len(E)
    for e,T in ts.items():
        p=0
        for j,i in enumerate(T):
            p=op.add(p,dif[e][j]);result[i]=op.mul(p,E[i][2])
        assert p+dif[e][-1]==0
    return result,op.result(),d

def positive(n):
    G={(u,v):(u*31+v*37)%11-5 or 1 for u,v in combinations(range(n),2) if v!=u+1}
    G.update({(u,u+1):[0,-1,1][u%3] for u in range(n-1)})
    E=[]
    for k in range(n):
        E.extend((u,u+1,(-1)**k*(-G[u,u+1] or 1)) for u in range(0,n-1,2))
        if 2*k+2<n:E.append((2*k+1,2*k+2,-2))
        if k%7==0:E.append((0,1,0))
    return G,E

def hostile(n):
    return {},[(u,v,1+(u+2*v)%4) for u,v in combinations(range(n),2)]

def literal(n,G,E):
    A=G.copy();triples=list(combinations(range(n),3))
    def count():return sum(A.get((u,v),0)*A.get((u,w),0)*A.get((v,w),0) for u,v,w in triples)
    s=count();out=[]
    for u,v,d in E:
        e=edge(u,v);A[e]=A.get(e,0)+d
        v=count();out.append(v-s);s=v
    return out

def main():
    p=ArgumentParser();p.add_argument('--positive',type=int,nargs='+',default=[12,32,64,128,256])
    p.add_argument('--hostile',type=int,nargs='+',default=[10,20,40,64]);args=p.parse_args()
    for name,make,sizes in [('positive',positive,args.positive),('hostile',hostile,args.hostile)]:
        for n in sizes:
            if n<4:p.error('sizes must be at least four')
            G,E=make(n)
            a,s=replay(n,G,E,False);b,m=replay(n,G,E,True);c,o,d=topology(n,G,E)
            assert a==b==c
            if n<=13:assert a==literal(n,G,E)
            if name=='positive':assert d==1 and o['range_routes']>0
            else:assert d==n-1 and o['triangles']==n*(n-1)*(n-2)//6
            print(json.dumps(dict(case=name,n=n,t=len(E),mutable_degeneracy=d,
                       sum_deltas=sum(a),exact=True,direct=s,memo=m,topology=o),sort_keys=True))
if __name__=='__main__':main()
