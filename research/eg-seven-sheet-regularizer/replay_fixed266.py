#!/usr/bin/env python3
"""Replay the exhaustive matching proofs for the fixed 266-vertex family."""
import json
from hashlib import sha256
from pathlib import Path
from sys import argv
import tarfile
from shape_replay import read,solve
from verify_fixed266_catalogue import catalogue

if __name__=="__main__":
    L=read(argv[1]);D=Path(argv[2]);P=Path(argv[3])
    assert L==[[w,g] for w,g in catalogue()]
    assert sha256(P.read_bytes()).hexdigest()=="433ed544ec9a9a75fedd3f1d2c5a19171486ed065ca21fdcfe89aaee02353215"
    print("Independently verified",len(L),"canonical capped starter classes",flush=True)
    counts={1:801,2:9574,3:5296}
    with tarfile.open(P,"r:gz") as ar:
        for i,(w,g) in enumerate(L):
            A=D/str(i)
            H=[]
            if i in counts:
                with ar.extractfile(f"./{i+56}.jsonl") as f:H=[json.loads(s) for s in f]
                if counts[i]:assert len(H)==counts[i]
            ok,n,_=solve(w,g,read(A/"unary.jsonl"),A/"binary.txt",H)
            assert not ok,(i,w,g)
            print(i,w,g,len(H),n,flush=True)
    print("All",len(L),"deck-invariant cubic completion searches exhausted")
