#!/usr/bin/env python3
"""Replay the complete list through total weight 32, using validated clauses."""
from hashlib import sha256
from pathlib import Path
from sys import argv
import json
import tarfile
from shape_replay import read,solve

if __name__=="__main__":
    classes=read(argv[1])
    data=Path(argv[2]);archive=Path(argv[3])
    assert sha256(archive.read_bytes()).hexdigest()=="bc7de0a54500cfb059ed1405b4822d2a24e26952c28d1abd33b0c655558b9fa5"
    assert len(classes)==16
    total=0
    with tarfile.open(archive,"r:gz") as f:
        for i,(w,g)in enumerate(classes):
            assert sum(w)<=32
            D=data/str(i)
            with f.extractfile(f"./{i}.jsonl")as q:
                rows=[json.loads(x)for x in q]
            ok,n,why=solve(w,g,read(D/"unary.jsonl"),D/"binary.txt",rows)
            assert not ok,(i,w,g)
            total+=len(rows)
            print(i,w,g,len(rows),n,flush=True)
    assert total==5432
    print("all 16 capped classes excluded, 5432 validated larger clauses")
