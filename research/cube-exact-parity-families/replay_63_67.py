#!/usr/bin/env python3
"""Compact constructive replay; only enumerate the small weighted cubes."""
from collections import Counter
from fractions import Fraction
from itertools import combinations
from random import Random
from pathlib import Path
import json
import sys

def eps(x,j):return -1 if (x&((1<<j)-1)).bit_count()%2 else 1
def adj_value(f,x,j):return eps(x,j)*f(x^1<<j)

# Construct the positive eigenfunction on the canonical four-cube.
eta=lambda x:int(x==0 or x==7)
g=lambda x:sum(adj_value(eta,x,j)for j in range(3))
U=tuple(g(x>>1)+(1 if not x&1 else -1)*eta(x>>1) for x in range(16))
assert set(U)=={-1,1}
assert all(sum(adj_value(U.__getitem__,x,j)for j in range(4))==2*U[x]for x in range(16))

# Validate the four-way lift on all local source basis vectors and target
# submasks, with no dependence on larger-dimension random tests.
phi=lambda x:x.bit_count()%2
for ell in (0,1):
    pulled=lambda x:U[x]*int(phi(x)==ell)
    for x in range(16):
        assert sum(adj_value(pulled,x,j)for j in range(4))==2*U[x]*int(1^phi(x)==ell)

def swap_bits(x,j):
    a,b=(x>>j)&1,(x>>(j+1))&1
    return (x^((3<<j) if a!=b else 0)),(-1 if a and b else 1)
# Independent finite controls for signed adjacent-coordinate conjugation.
for dim in (2,3,4,5):
  for j in range(dim-1):
    for x in range(1<<dim):
      for k in range(dim):
        y,s=swap_bits(x,j)
        z,t=swap_bits(y^1<<k,j)
        r=(j+(k==j)) if k in (j,j+1) else k
        assert z==x^1<<r and s*eps(y,k)*t==eps(x,r)
      y,s=swap_bits(x,j)
      assert (y.bit_count()-x.bit_count())%2==0

def spin(operations,x):
    z=1
    for tag,j in reversed(operations):
        if tag=='four':
            # Refined first coordinate occupies mask bits 0,…,3.
            m=x&15
            z*=U[m]
            x=((x>>4)<<1)|phi(m)
        elif tag=='swap':
            x,e=swap_bits(x,j)
            z*=e
        elif tag=='slice0':
            x<<=1
        else:
            raise ValueError(tag)
    assert x in (0,1)
    # The starting spin is +1 at both vertices of the weight-eight edge.
    return z

def row_field(operations,w,x):
    s=spin(operations,x)
    return s*sum(v*eps(x,j)*spin(operations,x^(1<<j))for j,v in enumerate(w))

def profile(operations,w):
    return Counter(row_field(operations,w,x)for x in range(1<<len(w)))

def refine_front(w,operations):
    a,*other=w
    assert a%2==0
    return [a//2]*4+other,operations+[('four',0)]

def lift_powers_of_two(weights,operations):
    w=weights.copy()
    ops=operations.copy()
    while any(t!=1 for t in w):
        p=next(i for i,t in enumerate(w)if t!=1)
        while p>0:
            w[p-1],w[p]=w[p],w[p-1]
            ops.append(('swap',p-1))
            p-=1
        w,ops=refine_front(w,ops)
    return w,ops

# Choose compact constant-eigenfield ancestor rather than the enormous
# all-unit cube Q64. Split only the first weighted coordinate each time.
w,F=[8],[]
for _ in range(3):
    w,F=refine_front(w,F)
assert w==[1,1,1,1,2,2,2,4,4,4]
assert profile(F,w)=={8:1024}
result={'u':''.join('+' if s>0 else '-' for s in U)}
for n,weights,ops,hist in [
    (63,w[1:],F+[('slice0',0)],{7:288,9:224}),
    (67,[2,*w[1:]],F,{7:448,9:576}),
]:
    H=profile(ops,weights)
    assert H==hist
    assert sum(x*x for x in weights)==n
    mean=Fraction(sum(k*v for k,v in H.items()),2**len(weights))
    assert mean==Fraction(n+63,16)  # signed-degree upper at r=8
    P=(n+mean)*2**(n-2)
    N=(n-mean)*2**(n-2)
    assert P.denominator==N.denominator==1
    unweighted,lift=lift_powers_of_two(weights,ops)
    assert len(unweighted)==n
    blocks=sum(x[0]=='four' for x in lift[len(ops):])
    # Complete field distribution follows from the verified local parity
    # map, which has exactly eight preimages for each source bit, times
    # bijective signed swaps. These are diagnostic spot checks, not the
    # argument for all 2^n vertices.
    assert n-len(weights)==3*blocks
    rng=Random(n)
    xvalues=(0,(1<<n)-1,*(rng.getrandbits(n)for _ in range(96)))
    for x in xvalues:
        assert row_field(lift,unweighted,x) in (7,9)
        sign=lambda a,j:eps(a,j)*spin(lift,a)*spin(lift,a^1<<j)
        j,k=rng.sample(range(n),2)
        assert sign(x,j)*sign(x,k)*sign(x^1<<j,k)*sign(x^1<<k,j)==-1
    bits=sum(1<<x for x in range(1<<len(weights)) if spin(ops,x)>0)
    print(f'n={n}: weights={weights}, base_fields={dict(sorted(H.items()))}, mean={mean}, positives={P}, negatives={N}, lift_blocks={blocks}')
    result[str(n)]={'weights':weights,'base_plus_mask':bits,'base_fields':dict(sorted(H.items())),'operations':lift,
                    'positives':int(P),'negatives':int(N)}
if len(sys.argv)==2:
    Path(sys.argv[1]).write_text(json.dumps(result,indent=2)+'\n')
