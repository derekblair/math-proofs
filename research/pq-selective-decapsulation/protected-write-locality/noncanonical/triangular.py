#!/usr/bin/env python3
"""One-bit exact two-layer synthetic admission with triangular flag groups."""
from random import Random

def qmin(b):
    if b<1:raise ValueError("width must be positive")
    q=1
    while q*(q+1)//2<b:q+=1
    return q

def positions(x):
    return tuple(j for j in range(x.bit_length()) if x>>j&1)

class Gate:
    def __init__(self,b):
        self.b=b;self.q=qmin(b);self.width=b+self.q;self.full=(1<<b)-1
        assert self.q==1 or (self.q-1)*self.q//2 < b
        sizes=[1]*self.q
        left=b-self.q
        for g in range(self.q):
            add=min(left,self.q-g-1);sizes[g]+=add;left-=add
        assert left==0 and sum(sizes)==b
        self.groups=[];self.of_id=[];self.flags=[];self.axes=[]
        start=0
        for g,k in enumerate(sizes):
            G=sum(1<<j for j in range(start,start+k));start+=k
            self.groups.append(G);self.of_id.extend([g]*k)
            F=sum(1<<j for j in range(g+1,g+k))
            self.flags.append(F)
            H=positions(self.full^G)+tuple(b+j for j in positions(F))
            assert len(H)==b-1
            self.axes.append(H)

    def decode(self,word):
        if not 0<=word<1<<self.width:return None
        z=word&self.full;f=word>>self.b
        if not f:return (0,z) if z!=self.full else None
        g=(f&-f).bit_length()-1
        if g>=self.q or f & ~((1<<g)|self.flags[g]):return None
        G=self.groups[g];missing=G&~z
        if missing.bit_count()>1:return None
        sem=sum(1<<j for j,a in enumerate(self.axes[g])
                if ((word>>a)&1) != int(a<self.b))
        if not missing:sem|=1<<(self.b-1)
        return 1,sem

    def commit(self,word,op):
        s=self.decode(word)
        if s is None:return False,word
        phase,j=op
        i,T=s
        if phase!=i or not 0<=j<self.b or T>>j&1:return False,word
        if i==0:
            a=self.b+self.of_id[j] if T|(1<<j)==self.full else j
        else:
            f=word>>self.b
            g=(f&-f).bit_length()-1
            if j==self.b-1:
                missing=self.groups[g]&~word
                assert missing.bit_count()==1
                a=missing.bit_length()-1
            else:a=self.axes[g][j]
        return True,word^(1<<a)

def reference(b,ideal,op):
    i,T=ideal
    p,j=op
    if not (0<=p<2 and 0<=j<b):return None
    old=(1<<(i*b))-1 | T<<(i*b)
    need=(1<<(p*b))-1
    bit=1<<(p*b+j)
    if old&bit or old&need!=need:return None
    final=old|bit
    full=(1<<b)-1
    if final&full==full:return 1,final>>b
    return 0,final

def exhaustive():
    total=0
    for b in range(1,10):
        G=Gate(b)
        valid={x:s for x in range(1<<G.width) if (s:=G.decode(x)) is not None}
        assert len(set(valid.values()))==2**(b+1)-1 and valid[0]==(0,0)
        for word,S in valid.items():
            for p in range(-1,3):
                for j in range(-1,b+1):
                    t=reference(b,S,(p,j))
                    ok,w=G.commit(word,(p,j))
                    assert (ok,valid[w])==(t is not None,t if t is not None else S)
                    assert (w^word).bit_count()==int(ok)
                    total+=1
    return total

def wide():
    rng=Random(73)
    total=0
    for b in (10,17,32,64,129,257):
        G=Gate(b)
        terminal={}
        for last in range(b):
            y=0;s=(0,0)
            first=[j for j in range(b) if j!=last];rng.shuffle(first);first.append(last)
            second=list(range(b));rng.shuffle(second)
            for p,ops in enumerate((first,second)):
                for j in ops:
                    ok,z=G.commit(y,(p,j))
                    assert ok and (z^y).bit_count()==1
                    s=reference(b,s,(p,j))
                    y=z;assert G.decode(y)==s
                    total+=1
            assert s==(1,G.full)
            g=G.of_id[last]
            assert terminal.setdefault(g,y)==y
        assert len(set(terminal.values()))==G.q
        if b==32:assert G.q==8 and G.width==40
    return total

if __name__=='__main__':
    print('exact exhaustive physical-state/request comparisons b=1..9:',exhaustive())
    print('wide controls, all possible last phase-0 identities:',wide())
    print('two width-32 layers: 40 protected bits, one change per admission')
