#!/usr/bin/env python3
"""Exact 3-marker rooted fork closure; no graph/cut assumptions."""
from itertools import combinations_with_replacement, product

def left(z):
    p,v=divmod(z,4)
    return 4*v+p

def right(z):
    p,v=divmod(z,4)
    return 4*(p^v)+v

def tau(z):
    p,v=divmod(z,4)
    return 4*p+(p^v)

def fork(f,g):
    mixed = {left(a)^right(b) for a in f for b in g}
    return frozenset(mixed | {tau(a) for a in mixed})

def closure():
    # Marker bits x=1, y=2, z=4; stored v_x,v_y, omitted v_z odd.
    states={(frozenset([0]),4),(frozenset([1]),1),(frozenset([2]),2)}
    while True:
        next_states=states|{(fork(f,g),s|t) for ((f,s),(g,t))
                            in combinations_with_replacement(states,2)}
        if states==next_states:
            return sorted(states, key=lambda fs: (sum(1<<z for z in fs[0]),fs[1]))
        states=next_states

def available(f,a,b):
    for z in f:
        p,v=divmod(z,4)
        wx,vy,px,py=(p^v)&1,v>>1,p&1,p>>1
        if (wx==a and (vy==b or py==b)) or (px==a and vy==b):
            return True
    return False

def replay():
    states=closure()
    bad=[]
    for f,s in states:
        if s&3!=3:
            continue
        bad.extend((sorted(f),s,a,b) for a,b in product(range(2),repeat=2)
                   if not available(f,a,b))
    assert bad==[],bad
    assert len(states)==83 and sum(s&3==3 for f,s in states)==72
    print('PASS',len(states),'tagged profiles, 72 contain x,y; exceptions:',len(bad))
    return states

if __name__=='__main__':
    import sys
    states=replay()
    if sys.argv[1:]==['--lean-list']:
        print(','.join(f'({sum(1<<z for z in f)},{s})' for f,s in states))
