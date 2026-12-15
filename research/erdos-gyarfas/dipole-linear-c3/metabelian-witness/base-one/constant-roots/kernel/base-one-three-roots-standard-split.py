#!/usr/bin/env python3
"""Pure text repartition of frozen ordinary-kernel C32 Tables/Routes.
Usage: splitter ORIGINAL-TABLES.lean ORIGINAL-ROUTES.lean MODULENAME > MODULENAME.lean
No logic or certificate changes. A check of each extracted range prevents dropping a block.
"""
from pathlib import Path
import re
import sys

TABHEAD="BaseOneKernelDeck"
TABJOIN="BaseOneKernelTables"
ROUTEHEAD="BaseOneKernelRouteHeads"
ROUTEJOIN="BaseOneKernelRoutes"
NAMESPACE="BaseOneCatalogue.Standard"
HEAD = ("noncomputable section\nnamespace "+NAMESPACE+
        "\nset_option maxRecDepth 8192\nset_option maxHeartbeats 0\n")
TAIL="end "+NAMESPACE+"\nend\n"

def splitblocks(body, pattern, n):
    spans=list(re.finditer(pattern,body,re.M))
    assert len(spans)==n and [int(m.group(1)) for m in spans]==list(range(n))
    first=spans[0].start()
    blocks=[body[m.start(): spans[i+1].start() if i+1<n else len(body)]
            for i,m in enumerate(spans)]
    assert body==body[:first]+"".join(blocks)
    return body[:first],blocks

def module(imports, body):
    return "".join("import "+i+"\n" for i in imports)+"\n"+HEAD+body+TAIL

def unframe(src):
    assert src.count(HEAD)==1 and src.endswith(TAIL)
    return src.split(HEAD)[1][:-len(TAIL)]

def assemble(tab,routes):
    tb=unframe(tab)
    assert tb.count("def alternatives : Array ReducedTest :=")==1
    i=tb.index("def alternatives : Array ReducedTest :=")
    pad,blocks=splitblocks(tb[:i],r"^def spec(\d+) : Test :=",10)
    assert not pad.strip()
    p={}
    tabs=[]
    for k in range(5):
        name=f"BaseOneKernelTableChunk{k}"
        tabs.append(name)
        p[name]=module([TABHEAD],"".join(blocks[2*k:2*k+2]))
    p[TABJOIN]=module(tabs,tb[i:])
    rb=unframe(routes)
    j=rb.index("theorem aTail_end")
    routetail=rb[j:]
    # 29 generated aTail successors announce the 29 route branches.
    tailspans=list(re.finditer(r"^def aTail(\d+) : List Row := aTail\d+\.drop 1$",rb[:j],re.M))
    assert [int(m.group(1)) for m in tailspans]==list(range(1,30))
    heads=[rb[:tailspans[0].start()]]
    groups=[]
    for i,m in enumerate(tailspans):
        body=rb[m.start():tailspans[i+1].start() if i+1<29 else j]
        at=body.index(f"def bt{i}_0 : List Row :=")
        h,b=body[:at],body[at:]
        assert re.fullmatch(r"def aTail\d+ : List Row := aTail\d+\.drop 1\ndef a\d+ : Row := aTail\d+\.head!\n",h)
        assert b.count(f"theorem route{i}_ok :")==1
        heads.append(h)
        groups.append(b)
    # Every original declaration preserved byte-for-byte; only aTail heads move earlier.
    assert rb==heads[0]+"".join(h+b for h,b in zip(heads[1:],groups))+routetail
    p[ROUTEHEAD]=module([TABJOIN],"".join(heads))
    rs=[]
    for k in range(5):
        name=f"BaseOneKernelRouteChunk{k}"
        rs.append(name)
        p[name]=module([ROUTEHEAD],"".join(groups[6*k:6*k+6]))
    p[ROUTEJOIN]=module(rs,routetail)
    return p

if __name__=="__main__":
    tb,rd,kind=sys.argv[1:4]
    out=assemble(Path(tb).read_text(encoding="utf-8"),Path(rd).read_text(encoding="utf-8"))
    print(out[kind],end="")
