#!/usr/bin/env python3
"""Synchronized tensor product of exact noncanonical two-layer codecs."""
from noncanonical_seed import BASE, before_after, base_commit

SMALL={0:(0,0),1:(1,0),3:(1,1)}

def layout(b):
    return [(5,3)]*(b//3)+[(2,1)]*(b%3)

def components(b,word):
    off=0
    for size,width in layout(b):
        x=word>>off & ((1<<size)-1)
        m=BASE if width==3 else SMALL
        yield off,size,width,x,m.get(x)
        off+=size
    assert off==2*b-b//3

def decode(b,word):
    if not 0 <= word < (1<<(2*b-b//3)):return None
    C=list(components(b,word))
    if any(row[4] is None for row in C):return None
    phase=int(all(s[0]==1 for *_,s in C))
    sub=0;consumed=0
    for _,_,width,x,(i,bits) in C:
        if i!=phase:
            if bits:return None
            bits=(1<<width)-1
        sub |= bits<<consumed
        consumed+=width
    return phase,sub

def commit(b,word,op):
    state=decode(b,word)
    if state is None:return False,word
    i,sub=state;phase,j=op
    if phase!=i or not 0<=j<b or sub>>j&1:return False,word
    for off,size,width,x,s in components(b,word):
        if j>=width:
            j-=width
            continue
        assert s[0]==i
        if width==3:
            y=base_commit(x,j)
            assert y is not None
        elif i==0:
            assert x==0
            y=1
        else:
            assert x==1
            y=3
        return True,word^((x^y)<<off)
    raise AssertionError

def check():
    total=0
    for b in range(3,9):
        width=2*b-b//3
        valid={x:s for x in range(1<<width) if (s:=decode(b,x)) is not None}
        assert valid[0]==(0,0)
        assert len(set(valid.values()))==2**(b+1)-1
        for x,s in valid.items():
            for i in range(-1,3):
                for j in range(-1,b+1):
                    t=before_after(b,s,i,j)
                    ok,y=commit(b,x,(i,j))
                    assert ok==(t is not None)
                    assert valid[y]==(t if ok else s)
                    assert (x^y).bit_count()==int(ok)
                    total+=1
    assert sum(bit for bit,_ in layout(32))==54
    print('synchronized tensor prerequisites, exact physical checks:',total)
    print('two antichains of width 32: 54 protected bits, one bit per admission')

if __name__=='__main__':
    check()
