from random import Random
from collections import Counter

def build(m,t,s,rng):
    possible=[(i,j) for i in range(2,t+1) for j in range(t,m)]
    assert possible
    mids=set(rng.sample(possible,min(s,len(possible))))
    lm=set(i for i,j in mids);rm=set(j for i,j in mids)
    mins={i for i in range(1,m) if i not in rm or rng.randrange(2)}
    maxs={i for i in range(2,m+1) if i not in lm or rng.randrange(2)}
    return mins,maxs,mids

def verify(m,t,mins,maxs,mids):
    s=len(mids)
    a=max(i for i,j in mids);b=min(j for i,j in mids)
    if t is not None:
        assert a<=t<=b
    left=Counter(i for i,j in mids);right=Counter(j for i,j in mids)
    def right_bonds(lo,hi):
        M={('MAX',i) for i in range(lo,hi+1) if (i in mins)+right[i]==1}
        J={('MIN',i) for i in range(lo,hi) if i in mins and i+1 in mins}
        for _,i in M:assert i in maxs and i+1 in maxs
        for _,i in J:assert i+1 in maxs and not left[i+1]
        return M|J
    def left_bonds(lo,hi):
        M={('MIN',i-1) for i in range(lo,hi+1) if (i in maxs)+left[i]==1}
        J={('MAX',i) for i in range(lo,hi) if i in maxs and i+1 in maxs}
        for _,j in M:assert j in mins and j+1 in mins
        for _,i in J:assert i in mins and not right[i]
        return M|J
    if m+b-a>2*((2*s+1)//3)+3:
        assert right_bonds(a+1,m-1) or left_bonds(2,b-1)
    lo,hi=(a,b) if a>b else (a,a) if t is None else (t,t)
    R=right_bonds(lo+1,m-1);L=left_bonds(2,hi-1)
    assert not (R&L)
    count=len(R)+len(L)
    effective=m-max(a-b,0)
    assert 2*count>=3*effective-4*s-11
    if effective>=2*s+4:assert count>s

def main():
    rng=Random(605962)
    hits=[0,0]
    for _ in range(7500):
        m=rng.randrange(4,61);t=rng.randrange(2,m)
        mins,maxs,mids=build(m,t,rng.randrange(1,min(80,m)+1),rng)
        verify(m,t,mins,maxs,mids)
        s=len(mids);a=max(i for i,j in mids);b=min(j for i,j in mids)
        hits[0]+=m+b-a>2*((2*s+1)//3)+3
        hits[1]+=m>=2*s+4
    print(f'7500 canonical height-three fixtures; improved balance triggered {hits[0]}, adjacent threshold triggered {hits[1]}')
    higher=hits0=hits1=0
    while higher<7500:
        m=rng.randrange(5,61)
        midlo,midhi=sorted(rng.sample(range(2,m),2))
        pool=[(i,j) for i in range(midlo,midhi+1) for j in range(i,midhi+1)]
        mids=set(rng.sample(pool,min(len(pool),rng.randrange(2,min(50,m)+1))))
        left={i for i,j in mids};right={j for i,j in mids}
        a=max(left);b=min(right);s=len(mids)
        if a<=b:continue
        mins={i for i in range(1,m) if i not in right or rng.randrange(2)}
        maxs={i for i in range(2,m+1) if i not in left or rng.randrange(2)}
        verify(m,None,mins,maxs,mids)
        higher+=1
        hits0+=m+b-a>2*((2*s+1)//3)+3
        hits1+=m-(a-b)>=2*s+4
    print(f'{higher} higher-height canonical fixtures; balance threshold triggered {hits0}, adjacent threshold triggered {hits1}')
if __name__=='__main__':main()
