#!/usr/bin/env python3
"""Exact replay of all new capped cyclic starters above order 245."""
from hashlib import sha256
from pathlib import Path
from subprocess import run
from sys import argv
from tempfile import TemporaryDirectory
import json
import tarfile
from shape_replay import read,solve

def verified_triples(raw):
    with TemporaryDirectory() as tmp:
        exe=Path(tmp)/"triple_verify"
        src=Path(__file__).resolve().with_name("triple_verify.cc")
        run(["g++","-O3","-std=c++20","-DTARGET_GAIN=3",str(src),"-o",str(exe)],check=True)
        p=run([str(exe)],input=raw,capture_output=True,check=True)
        assert p.stdout.decode().strip()=="literal triple exclusions checked 302534"
    out=[]
    for row in raw.splitlines():
        k,*v=map(int,row.split())
        assert k==3 and len(v)==9
        out.append(tuple(zip(v[::3],v[1::3],v[2::3])))
    assert len(set(out))==len(out)==302534
    return out

if __name__=="__main__":
    classes=read(argv[1]);data=Path(argv[2]);archive=Path(argv[3])
    assert sha256(archive.read_bytes()).hexdigest()=="1551badf49ccdfff333086f9f5759e1a60a3ef839b078f82f1f2bf1322c1c2fa"
    assert len(classes)==56 and [sum(w) for w,g in classes[44:]]==[38]*6+[39]*6
    with tarfile.open(archive,"r:gz") as f:
        tri=verified_triples(f.extractfile("./49.triples").read())
        print("Literal triple exclusions verified:",len(tri),flush=True)
        for i,(w,g) in enumerate(classes[44:50],44):
            D=data/str(i)
            cuts=[]
            if i in (48,49):
                with f.extractfile(f"./{i}.jsonl") as raw:
                    cuts=[json.loads(line) for line in raw]
                assert len(cuts)=={48:14205,49:9317}[i]
            if i==49:assert (w,g)==([2,2,2,4,4,24],[1,1,3])
            ok,n,_=solve(w,g,read(D/"unary.jsonl"),D/"binary.txt",cuts,
                         tri if i==49 else (), (12,4) if i==49 else ())
            assert not ok,(i,w,g)
            print(i,w,g,len(cuts),n,flush=True)
    print("12 new classes: six independent exact matching replays and six odd cubic orders")
