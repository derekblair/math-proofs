#!/usr/bin/env python3
"""Replay finite k=19 support exclusions using two positive-hint LRAT checkers."""
import argparse
from concurrent.futures import ProcessPoolExecutor
from hashlib import sha256
from pathlib import Path
import subprocess
import sys
from fixed5 import codes,gen

source=Path(__file__).resolve().parent
def digest(p):
    with p.open('rb') as f:
        return __import__('hashlib').file_digest(f,'sha256').hexdigest()

def run(job):
    case,holes,lab,solver,checker,dest,mode,time,discard=job
    prefix=dest/f'c{case:03d}-p{lab}'
    cnf=prefix.with_suffix('.cnf')
    lrat=prefix.with_suffix('.lrat')
    log=prefix.with_suffix('.solve')
    try:
        dim=gen(cnf,holes,lab,mode)
        with log.open('w') as f:
            try:
                p=subprocess.run([solver,'--lrat','--no-binary',str(cnf),str(lrat)],stdout=f,timeout=time if time>0 else None)
            except subprocess.TimeoutExpired:return (case,lab,'timeout',dim)
        if p.returncode!=20:return (case,lab,'SAT' if p.returncode==10 else str(p.returncode),dim)
        with lrat.open('rb') as f:
            first=subprocess.check_output([checker,str(cnf)],stdin=f,text=True).strip()
        second=subprocess.check_output([sys.executable,str(source/'verify_lrat.py'),str(cnf),str(lrat)],text=True).strip()
        ch,lh=digest(cnf),digest(lrat)
        if discard: lrat.unlink()
        return (case,lab,'VERIFIED',dim,(ch,lh),first,second)
    finally:cnf.unlink(missing_ok=True)

def main():
    p=argparse.ArgumentParser()
    for v in ('cadical','checker','data','dest'):p.add_argument(v,type=Path)
    p.add_argument('--jobs',type=int,default=6)
    p.add_argument('--mode',choices=['geom','mod4','exact'],default='mod4')
    p.add_argument('--timeout',type=float,default=0)
    p.add_argument('--discard-traces',action='store_true')
    a=p.parse_args()
    a.dest.mkdir(parents=True,exist_ok=True)
    cc=dict(codes(a.data))
    assert len(cc)==649
    jobs=[(i,H,lab,a.cadical.resolve(),a.checker.resolve(),a.dest,a.mode,a.timeout,a.discard_traces)
          for i,H in cc.items() for lab in (5,)]
    good=0
    with (a.dest/'MANIFEST.sha256').open('w') as manifest, ProcessPoolExecutor(a.jobs) as e:
        for row in e.map(run,jobs,chunksize=1):
            print(*row,flush=True)
            if row[2]=='VERIFIED':
                good+=1
                pref=f'c{row[0]:03d}-p{row[1]}'
                for h,ext in zip(row[4],('cnf','lrat')):
                    print(h,f'{pref}.{ext}',file=manifest,flush=True)
    print('SUMMARY',good,'of',len(jobs))
    if good!=len(jobs):sys.exit(1)
if __name__=='__main__': main()
