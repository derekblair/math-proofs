#!/usr/bin/env python3
"""Emit all necessary opposite-mean leaves; or format one trace for exact lifting."""
import sys
from pathlib import Path
if sys.argv[1]=="patch":
    t=Path(sys.argv[2]).read_text()
    w="return hi>=m&&enHi>=hTarget&&js==J&&occ.test(m);"
    assert t.count(w)==1
    t=t.replace(w,r'''if(!(hi>=m&&enHi>=hTarget&&js==J&&occ.test(m)))return false;
     printf("OPP p=%d np=%d loss=%d m=%d oppFlips=%d oppWeight=%d h=%d radical=%d j=%d\n",p,np,loss,m,ko,wo,hTarget,radical,j);
     printf("SITES");for(size_t u=0;u<L.size();++u)if((in>>u)&1)printf(" %d",L[u]);puts("");
     printf("MODS");for(auto [x,a]:mod)printf(" %d:%d",x,a);puts("");
     printf("ODD");for(int x=0;x<128;++x)if(W[x]&&(!a[x]||find(X.begin(),X.end(),x)!=X.end()))printf(" %d",x);puts("");
     printf("YS");for(int y:ys)printf(" %d",y);puts("");
     printf("PHASE");for(int y:ys)printf(" %d",outphase[y]);puts("");
     printf("MEANS");for(auto c:cuts)printf(" %d",c.root-2*loss+4*pc(c.neg&in));puts("");
     return false; // continue and trace the other possible leaves''')
    print(t,end="")
elif sys.argv[1]=="input":
    for line in Path(sys.argv[2]).read_text().splitlines():
        if not line.strip():continue
        tag,*fields=line.split()
        if tag=="OPP":
            p={k:int(v) for k,v in (s.split("=") for s in fields)}
        if tag=="MODS":
            mods=[tuple(map(int,s.split(":"))) for s in fields]
        if tag=="ODD": odd=list(map(int,fields))
        if tag=="YS": ys=list(map(int,fields))
        if tag=="PHASE": sig=list(map(int,fields))
        if tag!="MEANS": continue
        m=list(map(int,fields))
        assert len(m)==len(ys)==len(sig)==len(set(ys))==64
        assert all(y<(y^p["radical"]) for y in ys)
        E=128*(p["oppWeight"]+3*p["oppFlips"]+6*sum(a==4 for _,a in mods))
        diff=E-2*sum(u*u for u in m)
        assert diff>=0 and diff%32==0
        if len(sys.argv)>3 and sys.argv[3]=="odd":
            assert not mods and p["p"]==p["np"]==0 # use this mode only in the zero-pair replay
            pivot=1<<(p["radical"].bit_length()-1)
            projected=[(x&(pivot-1))|((x>>1)&-pivot) for x in odd]
            assert len(set(projected))==len(odd)
            print(p["m"],diff//32,-2,sum(1<<x for x in projected))
        else:
            print(p["m"],diff//32,-1)
        print(" ".join(f"{u} {s}" for y,u,s in sorted(zip(ys,m,sig))))
else:
    raise SystemExit("usage: trace.py patch BASE_CPP | trace.py input TRACE_LOG")
