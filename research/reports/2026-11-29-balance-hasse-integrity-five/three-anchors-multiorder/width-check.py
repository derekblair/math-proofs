#!/usr/bin/env python3
from functools import cache

def max_picked(j):
    lines=open(f'majority-{j}.txt').read().splitlines()
    L,m,*_=map(int,lines[0].split())
    B=[int(row.split()[1]) for row in lines[2+L:]]
    assert len(B)==m
    @cache
    def mx(S):
        if not S:return 0
        bit=S&-S
        R=S^bit
        return max(mx(R),1+mx(R&B[bit.bit_length()-1]))
    return mx((1<<m)-1)

if __name__=='__main__':
    v=[max_picked(j) for j in range(5)]
    assert v==[12,10,11,11,10]
    print('independent maximum component counts per case',v)
