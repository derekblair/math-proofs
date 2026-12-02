#!/usr/bin/env python3
"""Independent scheduling; the C++ cursor is the only authority for progress."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import subprocess,time,sys
p=argparse.ArgumentParser()
p.add_argument("root",type=Path)
p.add_argument("--budget",type=int,default=8_000_000)
p.add_argument("--workers",type=int,default=4)
p.add_argument("--seconds",type=float,default=45)
p.add_argument("--bin",type=Path,default=Path(__file__).resolve().with_name("shard"))
p.add_argument("--summary",action="store_true")
a=p.parse_args()
lines=(a.root/"manifest").read_text().splitlines()
magic,n,target,length,prep=lines[0].split()
N=int(length)
assert magic=="eg-shards-v1"
assert len(lines)==N+1 and [int(s.split()[0]) for s in lines[1:]]==list(range(N))
assert a.budget>0 and a.workers>0 and a.seconds>0
def status(i):
    f=a.root/"cursors"/str(i)
    if not f.is_file():return None
    with f.open() as fd: fields=fd.readline().split()
    assert len(fields)==8 and fields[0]=="eg-cursor-v1" and fields[1]==n and int(fields[2])==i
    _,_,_,cut,nodes,leaves,pending,found=fields
    vals=tuple(map(int,(cut,nodes,leaves,pending,found)))
    assert all(x>=0 for x in vals)
    return vals
def report():
    states=[status(i) for i in range(N)]
    done=sum(s is not None and not s[3] and not s[4] for s in states)
    hit=sum(bool(s and s[4]) for s in states)
    part=sum(bool(s and s[3] and not s[4]) for s in states)
    print(f"ORDER {n} SHARDS {N} DONE {done} PART {part} UNSTARTED {N-done-part-hit} FOUND {hit} STEPS {sum(s[1] for s in states if s)} TESTED {sum(s[2] for s in states if s)} PREP {prep}",flush=True)
    return hit,done
def work(i):
    return subprocess.run([str(a.bin.resolve()),"run",n,str(a.root),str(i),str(a.budget)],text=True,capture_output=True)
if a.summary:
    hits,_=report()
    sys.exit(bool(hits))
start=time.monotonic()
last=start
with ThreadPoolExecutor(max_workers=a.workers) as workers:
    while time.monotonic()-start<a.seconds:
        states=[status(i) for i in range(N)]
        if any(s and s[4] for s in states): report();sys.exit(1)
        active=[i for i,s in enumerate(states) if s is None or s[3]]
        if not active:break
        active.sort(key=lambda i:((states[i] or (0,0))[0], i))
        for r in workers.map(work,active[:a.workers]):
            if r.returncode:
                sys.stdout.write(r.stdout);sys.stderr.write(r.stderr)
                report();sys.exit(r.returncode)
        if time.monotonic()-last>12: report();last=time.monotonic()
hits,_=report()
sys.exit(bool(hits))
