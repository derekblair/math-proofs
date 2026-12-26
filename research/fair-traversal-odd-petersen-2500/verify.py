#!/usr/bin/env python3
"""Exact fair-traversal certificates; independent of the path search."""
import gzip
import sys

def cases(lo,hi):
    return {(n,k) for n in range(lo+(lo%2==0),hi+1,2)
            for k in range(2,(n+1)//2) if (k*k+1)%n==0}

def check(n,k,path,claimed):
    assert n>=5 and n%2 and 2<=k and 2*k<n and (k*k+1)%n==0
    assert len(path)==2*n and set(path)==set(range(2*n))
    count=0
    for u,v in zip(path,path[1:]):
        if u//n!=v//n:
            assert u%n==v%n
            count+=1
        else:
            step=1 if u<n else k
            assert (v-u)%n in (step,n-step)
    assert count==claimed
    return count

def read(paths):
    for f in paths:
        op=gzip.open if str(f).endswith(".gz") else open
        with op(f,"rt") as stream:
            for line in stream:
                parts=line.split()
                if str(f).endswith(".gz"):
                    n,k,h,start=map(int,parts[:4])
                    assert len(parts)==5 and len(parts[4])==2*n-1
                    p=[start]
                    for d in parts[4]:
                        u=p[-1]
                        if d=="2": p.append((u+n)%(2*n))
                        else:
                            assert d in "01"
                            step=1 if u<n else k
                            turn=step if d=="0" else -step
                            p.append((u//n)*n+((u%n+turn)%n))
                else: n,k,h,*p=map(int,parts)
                yield n,k,h,p

if __name__=="__main__":
    lo,hi=map(int,sys.argv[1:3])
    target=cases(lo,hi); good=set();fail=set()
    for n,k,h,p in read(sys.argv[3:]):
        assert (n,k) in target
        count=check(n,k,p,h)
        if 3*count>=2*n-1:
            good.add((n,k))
            # Rational convex combination of the 1-spoke path and this one.
            a,b=3*count-(2*n-1),2*n-4
            assert a>=0 and b>0 and 3*(a+b*count)==(a+b)*(2*n-1)
        else:
            fail.add((n,k))
    assert good==target, sorted(target-good)
    print(len(good),"exact certificates for normalized odd-order pairs in", (lo,hi))
