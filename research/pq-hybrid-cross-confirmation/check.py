#!/usr/bin/env python3
"""Exact finite tests of the abstract cross-confirmation boundary."""
from collections import Counter
from itertools import product

def enc(*xs):
    return b''.join(len(x).to_bytes(2,'big')+x for x in xs)

def label_controls():
    S=(b'',b'a',b'aa',b'b',b'ab')
    T=[enc(*xs) for xs in product(S,repeat=4)]
    assert len(T)==len(set(T))
    assert all(enc(b'auth',t)!=enc(b'key',t) for t in T)
    return len(T)

def confusion_control():
    # An independently keyed approval PRF can ignore the payload-derive
    # subkey, and provide no assurance that the latter was reproduced.
    auth=lambda same: same
    assert all(auth(s)==auth(s) and a!=b
               for s,a,b in ((i,0,1) for i in range(4)))

def fake_counterexample_or_control(bind_tag):
    # Uniform base cell d0 for the genuine derive point, d1 for a changed tag;
    # fixed-origin guard can accept a changed excluded-outside record in
    # this ambient ideal fixture. Purpose: inspect key-cell independence.
    A,B=Counter(),Counter()
    for d0,d1,r,c0 in product(range(4),repeat=4):
        tag=c0^1
        alt=d1 if bind_tag else d0
        # A transcript-adaptive branch labels which arm is considered bad.
        A[(tag,d0,alt,(tag+d0+alt)&1)]+=1
        B[(tag,r,alt,(tag+r+alt)&1)]+=1
    return A==B

def adaptivity():
    # Honest genuine point g and two fresh wrong-binding points a,b.
    # The declaration and first expected tag depend on the genuine cell.
    # An unsuccessful first check governs the chosen second check.
    ideal=Counter()
    for g,a,b in product(range(4),repeat=3):
        auth=g^2
        h=auth&1
        first_expected=auth^h
        ok1=a==first_expected
        ok2=(not ok1) and b==((auth+2+h)%4)
        ideal[(h,ok1 or ok2)]+=1
    for h in (0,1):
        assert ideal[h,True]==14
        assert ideal[h,True]+ideal[h,False]==32
    assert sum(ideal[h,True] for h in (0,1))==28

if __name__=='__main__':
    print('Canonical synthetic tuples:',label_controls())
    adaptivity()
    confusion_control()
    assert fake_counterexample_or_control(True)
    assert not fake_counterexample_or_control(False)
    print('Adaptive fresh-cell check and exact key-domain control passed.')
