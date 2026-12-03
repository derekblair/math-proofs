#!/usr/bin/env python3
"""Witness-driven exact search after exhaustive unary and binary filters."""
import argparse,json
from pathlib import Path
from subprocess import run
from lazy import check,dyadic

def main():
    p=argparse.ArgumentParser()
    p.add_argument("pool");p.add_argument("binary");p.add_argument("clauses")
    p.add_argument("--rounds",type=int,default=300)
    p.add_argument("--limit",type=int,default=128)
    p.add_argument("--timeout",type=int,default=10)
    p.add_argument("--nodes",type=int,default=2000000)
    p.add_argument("--witnesses")
    args=p.parse_args()
    C=Path(args.clauses);C.touch()
    cuts={tuple(zip(row[1::3],row[2::3],row[3::3]))for row in
          (list(map(int,line.split()))for line in C.read_text().splitlines())}
    print("warm larger clauses",len(cuts),flush=True)
    best=None
    for j in range(args.rounds):
        p=run(["./exact_search",args.pool,args.binary,args.clauses,str(args.nodes)],
              capture_output=True,text=True,check=True)
        if not p.stdout:
            print(j,p.stderr.strip(),flush=True)
            break
        Q=[tuple(map(int,x.split()))for x in p.stdout.splitlines()]
        assert len(Q)==15
        R=check(j,Q,args.limit,args.timeout)
        if R is None:
            print("oracle inconclusive",flush=True);break
        if not R:
            print("EXACT HIT",Q,flush=True);break
        counts=tuple(sum(k==c for k,_,_ in R)for c in dyadic)
        if best is None or counts<best:
            best=counts
            print("best",j,counts,Q,flush=True)
        nnew=0; prior=set(cuts)
        with C.open("a") as f:
            for k,T,W in R:
                assert T not in prior,"solver reproduced a proven obstruction";
                if T in cuts:continue
                cuts.add(T);nnew+=1
                f.write(str(len(T))+" "+" ".join(str(v)for t in T for v in t)+"\n")
                if args.witnesses:
                    with open(args.witnesses,"a")as g:g.write(json.dumps([k,T,W],separators=(",",":"))+"\n")
        if j%10==0:print("round",j,"counts",counts,"new",nnew,"total",len(cuts),p.stderr.strip(),flush=True)

if __name__=="__main__":main()
