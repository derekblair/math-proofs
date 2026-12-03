#!/usr/bin/env python3
"""Independent replay through weight 37 with exact parity exclusions."""
from hashlib import sha256
from pathlib import Path
from sys import argv
import json
import tarfile
from shape_replay import read,solve

if __name__=="__main__":
    classes=read(argv[1]);data=Path(argv[2])
    A,B=map(Path,argv[3:5])
    assert sha256(A.read_bytes()).hexdigest()=="bc7de0a54500cfb059ed1405b4822d2a24e26952c28d1abd33b0c655558b9fa5"
    assert sha256(B.read_bytes()).hexdigest()=="7556e28e3ac2f22f84fa4b0f5fc63d601865326f9793ddfed41ed19c3cd227e0"
    assert len(classes)==44
    parity=even=clauses=0
    with tarfile.open(A,"r:gz")as f,tarfile.open(B,"r:gz")as g:
        for i,(w,z)in enumerate(classes):
            assert sum(w)<=37
            if sum(w)%2:
                parity+=1
                continue
            D=data/str(i)
            with (f if i<16 else g).extractfile(f"./{i}.jsonl")as q:
                cuts=[json.loads(line)for line in q]
            ok,n,why=solve(w,z,read(D/"unary.jsonl"),D/"binary.txt",cuts)
            assert not ok,(i,w,z)
            even+=1;clauses+=len(cuts)
            print(i,w,z,len(cuts),n,flush=True)
    assert (parity,even,clauses)==(12,32,5906)
    print("all",parity+even,"classes ruled out;",even,"finite matching replays,",parity,"odd cubic orders")
