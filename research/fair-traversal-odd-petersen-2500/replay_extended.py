#!/usr/bin/env python3
"""Rebuild the extended catalogue deterministically and check every witness."""
import argparse
from pathlib import Path
import subprocess
import tempfile

from verify import cases, check

THIS=Path(__file__).resolve().parent


def decoded(line):
    n,k,h,*p=map(int,line.split())
    return n,k,h,p


def okay(n,k,h,p):
    count=check(n,k,p,h)
    return 3*count>=2*n-1


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("upper",type=int,nargs="?",default=10000)
    parser.add_argument("--lower",type=int,default=2501)
    parser.add_argument("--write-catalogue",type=Path,default=None)
    args=parser.parse_args()
    targets=cases(args.lower,args.upper)
    got=set();missing=[]; lines={} if args.write_catalogue else None
    with tempfile.TemporaryDirectory() as tmp:
        gen=Path(tmp)/"paths"
        subprocess.run(["c++","-O3",str(THIS/"rotate_switch_retry.cc"),"-o",str(gen)],check=True)
        with subprocess.Popen([str(gen),str(args.lower),str(args.upper),"300000"],
                              stdout=subprocess.PIPE,text=True) as proc:
            for line in proc.stdout:
                n,k,h,p=decoded(line)
                assert (n,k) in targets and (n,k) not in got
                if okay(n,k,h,p):
                    got.add((n,k))
                    if lines is not None: lines[n,k]=line
                else:
                    missing.append((n,k))
            assert proc.wait()==0
        for n,k in missing:
            for seed in (401839,476589,72387,616393,613759):
                raw=subprocess.check_output([str(gen),str(n),str(n),"1800000",str(seed),str(k)],text=True)
                a,b,h,p=decoded(raw.strip())
                assert (a,b)==(n,k)
                if okay(n,k,h,p):
                    got.add((n,k))
                    if lines is not None: lines[n,k]=out
                    break
        assert targets==got, sorted(targets-got)
    print(len(got),"independently checked extended positive certificates;",len(missing),"targeted retries")


if __name__=="__main__":
    main()
