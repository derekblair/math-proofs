#!/usr/bin/env python3
"""Synthetic internally warped two-layer gadgets; no deployment."""
from collections import deque

# This table has one full terminal and changes some *proper* first-layer
# representations. The terminal has Hamming weight 4, not the canonical 6.
W4 = {0:(0,0),1:(0,1),2:(0,2),3:(0,3),4:(0,4),5:(0,5),
      6:(1,4),7:(1,0),14:(1,6),15:(1,2),18:(0,6),20:(0,6),
      22:(1,0),30:(1,2),38:(1,5),39:(1,1),46:(1,7),47:(1,3),
      54:(1,1),62:(1,3)}

def width2_warp():
    R={0:(0,0),1:(0,1),2:(0,2)}
    for i in range(2):
        start=(1<<(1-i))|(1<<(2+i))
        axes=tuple((2+1-i) if j==i else j for j in range(2))
        for subset in range(4):
            x=start ^ sum(1<<a for j,a in enumerate(axes) if subset>>j&1)
            assert R.setdefault(x,(1,subset))==(1,subset)
    return R

def reference(b,state,phase,j):
    i,s=state
    mask=(1<<(b*i))-1 | s<<(b*i)
    need=(1<<(b*phase))-1
    if need & ~mask or mask>>(b*phase+j)&1:return None
    mask|=1<<(b*phase+j)
    full=(1<<b)-1
    return (1,mask>>b) if mask&full==full else (0,mask)

def check(b,d,R,want):
    terminal=[u for u,s in R.items() if s==(1,(1<<b)-1)]
    assert len(terminal)==1 and terminal[0].bit_count()==want and R[0]==(0,0)
    assert all(0<=x<1<<d for x in R)
    all_states={(0,x) for x in range((1<<b)-1)} | {(1,x) for x in range(1<<b)}
    assert set(R.values())==all_states
    transitions={}
    for u,s in R.items():
        for p in range(2):
            for j in range(b):
                t=reference(b,s,p,j)
                if t is not None:
                    options=[u^(1<<k) for k in range(d) if R.get(u^(1<<k))==t]
                    assert options
                    transitions.setdefault(u,[]).append(min(options))
    todo=[0];visited={0}
    while todo:
        x=todo.pop()
        for y in transitions.get(x,()):
            if y not in visited:visited.add(y);todo.append(y)
    assert {R[x] for x in visited}==all_states
    return len(R), len(visited), terminal[0], sum(terminal[0]^(1<<j) in R for j in range(d))

if __name__=='__main__':
    print('width2 rows, reachable, unique terminal, terminal neighbors:',check(2,4,width2_warp(),2))
    print('width3 rows, reachable, unique terminal, terminal neighbors:',check(3,6,W4,4))
