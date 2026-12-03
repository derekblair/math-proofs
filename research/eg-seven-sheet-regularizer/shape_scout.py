#!/usr/bin/env python3
"""Instantiate matching proof generators on another synthetic weighted cover."""
from argparse import ArgumentParser
from concurrent.futures import ThreadPoolExecutor
from itertools import combinations
from pathlib import Path
from subprocess import run
import json,re
p=ArgumentParser()
p.add_argument("shapes")
p.add_argument("--limit",default=24,type=int)
p.add_argument("--dest",default="/tmp/peter-eg-shapes")
p.add_argument("--skip",default=0,type=int)
p.add_argument("--stop",default=100000,type=int)
p.add_argument("--refine",default=0,type=int)
a=p.parse_args()
ROOT=Path(__file__).resolve().parent
D=Path(a.dest);D.mkdir(parents=True,exist_ok=True)

def put(source,weights,gains,target):
    txt=(ROOT/source).read_text()
    n=sum(weights)-2;k=(n-4)//2;v=n*7
    # The same algorithms, changing only graph size and immutable base.
    txt=re.sub(r'\bV=238\b',f'V={v}',txt)
    txt=re.sub(r'\bN=34\b',f'N={n}',txt)
    txt=re.sub(r'\bK=15\b',f'K={k}',txt)
    txt=re.sub(r'\bW=19\b',f'W={(7*(n-4)*(n-5)//2+63)//64}',txt)
    txt=txt.replace('array<int,36>','array<int,64>')
    txt=txt.replace('{1,1,2,2,1,29}','{'+','.join(map(str,weights))+'}')
    txt=txt.replace('{0,0,0,1,1,EG_LAST_GAIN}','{0,0,0,'+','.join(map(str,gains))+'}')
    txt=txt.replace('uint32_t','uint64_t').replace('<<30','<<'+str(n-4))
    txt=txt.replace('next==34','next==N').replace('b<34','b<N').replace('d<34','d<N')
    txt=txt.replace('constexpr int S=7,V='+str(v)+';','constexpr int S=7,V='+str(v)+',N='+str(n)+';')
    txt=txt.replace('uint16_t ids','uint32_t ids').replace('static_cast<uint16_t>','static_cast<uint32_t>')
    txt=txt.replace('uint8_t','uint16_t')
    (target/source).write_text(txt)
    run(['g++','-O3','-std=c++20',source,'-o',source[:-3]],cwd=target,check=True)

def graph(weights,gains,added=()):
    ans={}
    def put(a,b,g,tag):
        for i in range(7):
            u=tuple(sorted((7*a+i,7*b+(i+g)%7)))
            assert u not in ans and u[0]!=u[1]
            ans[u]=tag
    nxt=4
    for (a,b),l,g in zip(combinations(range(4),2),weights,[0,0,0]+gains):
        for j in range(1,l):
            put(a,nxt,0,None);a=nxt;nxt+=1
        put(a,b,g,None)
    for j in added:put(*j,tag=j)
    return ans

def blocked(w,g,target):
    old=graph(w,g)
    F=set()
    for s in (target/'unary.jsonl').read_text().splitlines():
        k,[edge],cycle=json.loads(s)
        e=tuple(edge);M=graph(w,g,[e])
        assert k in (4,8,16,32) and len(cycle)==len(set(cycle))==k
        assert e not in F
        sub={M[tuple(sorted((i,j)))] for i,j in zip(cycle,cycle[1:]+cycle[:1])}
        assert sub-{None}=={e}
        F.add(e)
    n=sum(w)-2
    out=[]
    for a,b in combinations(range(4,n),2):
        for g in range(7):
            e=(a,b,g)
            if e not in F and tuple(sorted((7*a,7*b+g))) not in old:
                out.append(e)
    return len(F),out

for j,line in enumerate(open(a.shapes)):
    w,g=json.loads(line)
    if sum(w)>a.limit or j>=a.stop:break
    if j<a.skip:continue
    if sum(w)%2:
        print(j,w,g,"ODD cubic order",flush=True);continue
    tgt=D/str(j);tgt.mkdir(exist_ok=True)
    names=('unary.cc','binary.cc','binary_verify.cc','exact_search.cc')
    with ThreadPoolExecutor(max_workers=4)as ex:
        list(ex.map(lambda name:put(name,w,g,tgt),names))
    def contain(exe,args,src,dst):
        with (tgt/src).open() as fin,(tgt/dst).open('w')as fout:
            run(['./'+exe,*args],stdin=fin,stdout=fout,cwd=tgt,check=True)
    (tgt/'empty').touch()
    contain('unary',['32'],'empty','unary.jsonl')
    cuts,edges=blocked(w,g,tgt)
    (tgt/'pool.txt').write_text(''.join(f'{a} {b} {g}\n'for a,b,g in edges))
    contain('binary',['32'],'pool.txt','binary.txt')
    contain('binary_verify',[],'binary.txt','verified.txt')
    (tgt/'empty').touch()
    q=run(['./exact_search','pool.txt','binary.txt','empty','10000000'],
          cwd=tgt,check=True,text=True,capture_output=True)
    print(j,w,g,'single verified',cuts,'pool',len(edges),q.stderr.strip(),flush=True)
    (tgt/'candidate.txt').write_text(q.stdout)
    if not q.stdout or not a.refine:
        continue
    put('mitm.cc',w,g,tgt)
    clauses=set()
    (tgt/'higher.txt').write_text("")
    (tgt/'higher.jsonl').write_text("")
    for it in range(a.refine):
        Q=[tuple(map(int,r.split()))for r in q.stdout.splitlines()]
        E=graph(w,g,Q)
        batch={}
        for k in (4,8,16,32):
            stats=run(['./mitm',str(k),'192'],cwd=tgt,check=True,input=q.stdout,
                      text=True,capture_output=True,timeout=15)
            rows=stats.stdout.splitlines()
            assert rows[-1].split()[0] in ('EXHAUSTED','LIMIT')
            for row in rows[:-1]:
                _,tag,_,*seq=row.split()
                C=list(map(int,seq))
                assert len(C)==len(set(C))==k
                S0=tuple(sorted({E[tuple(sorted((u,v)))]for u,v in zip(C,C[1:]+C[:1])}-{None}))
                assert S0 and sum(1<<Q.index(e) for e in S0)==int(tag)
                assert S0 not in clauses
                batch.setdefault(S0,[k,S0,C])
        if not batch:
            print(j,'EXACT HIT',Q,flush=True);break
        with (tgt/'higher.txt').open('a')as f,(tgt/'higher.jsonl').open('a')as c:
            for S0,V in batch.items():
                f.write(str(len(S0))+" "+ " ".join(str(v) for e in S0 for v in e)+"\n")
                c.write(json.dumps(V,separators=(",",":"))+"\n")
        clauses.update(batch)
        q=run(['./exact_search','pool.txt','binary.txt','higher.txt','10000000'],
              cwd=tgt,check=True,text=True,capture_output=True)
        if not q.stdout:
            print(j,'refined',it+1,len(clauses),q.stderr.strip(),flush=True)
            break
