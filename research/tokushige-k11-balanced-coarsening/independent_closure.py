from collections import Counter, deque
from pathlib import Path
from math import factorial,prod
import sys
def enum(rem,lim,low=1):
    if not rem:
        yield ()
    elif lim:
        for i in range(low,rem+1):
            for x in enum(rem-i,lim-1,i):yield (i,)+x
def combine(q,i,j):
    return tuple(sorted((*q[:i],*q[i+1:j],*q[j+1:],q[i]+q[j])))
def merged(q):
    return {combine(q,i,j) for i in range(len(q)) for j in range(i+1,len(q))}
def single(q):
    if len(q)>=2 and q[0]==1:
        return {combine(q,0,j) for j in range(1,len(q))}
    return set()
def mass(q):
    m=Counter(q)
    m[0]=9-len(q)
    return factorial(9)//prod(factorial(v) for v in m.values())
paths=sys.argv[1:4]
ordinary=set()
baseline={}
for l in Path(paths[0]).read_text().splitlines():
    s=l.split()
    if s[0]!="known":continue
    tag,*a=map(int,s[1:])
    a=tuple(a)
    if tag==0:ordinary.add(a)
    baseline[a]=mass(a)
for l in Path(paths[1]).read_text().splitlines():
    if not l[0].isdigit():continue
    q,_,w,tot,_=l.split()
    q=tuple(map(int,q.rstrip(',').split(',')))
    assert q not in baseline and mass(q)==int(tot)
    baseline[q]=int(w)
for l in Path(paths[2]).read_text().splitlines():
    if l.count('\t')!=4:continue
    q,tar,raw,over,net=l.split()
    q=tuple(map(int,q.split(',')))
    assert baseline.get(q,0)==int(over) and mass(q)==int(raw)
    baseline[q]=int(raw)
assert sum(baseline.values())==77384871
cl=set(ordinary); todo=deque(cl)
while todo:
    for v in merged(todo.popleft())-cl:
        cl.add(v);todo.append(v)
seen=0; totals=[0,0]; rows=[[],[]]; remaining={}
for q in enum(34,9):
    seen+=1
    new=mass(q)-baseline.get(q,0)
    if not new:continue
    tag=0 if q in cl else 1 if single(q)&cl else -1
    if tag<0:remaining[q]=new
    else:
        totals[tag]+=new;rows[tag].append(q)
assert seen==5708 and len(cl)==2530
assert totals==[19991259,9710289] and list(map(len,rows))==[1412,533]
print("closure",len(cl),"direct",len(rows[0]),totals[0],"singleton",len(rows[1]),totals[1])
print("new",sum(totals),"total",sum(totals)+sum(baseline.values()),"remaining",len(remaining),sum(remaining.values()))
with open('REMAINING.tsv','w') as f:
    for q,w in sorted(remaining.items(),key=lambda t:(-t[1],t[0])):
        print(','.join(map(str,q)),w,sep='\t',file=f)
with open('CLOSURE.tsv','w') as f:
    for v in sorted(cl):print(','.join(map(str,v)),file=f)
