"""Deterministic CNF for the eight-cut support incompatibility theorem.

It deliberately encodes only necessary local conditions. An accepting
UNSAT proof rules out this relaxation, not arbitrary degree-four graphs.
"""
from argparse import ArgumentParser
from itertools import combinations
from pathlib import Path


def matchings(labels):
    if not labels:
        yield ()
    else:
        x,*others=labels
        for y in others:
            for rest in matchings(tuple(z for z in others if z!=y)):
                yield ((x,y),)+rest


def connected(a,b):
    have={0}
    while True:
        nxt=have|{y for x,y in a+b if x in have}|{x for x,y in a+b if y in have}
        if nxt==have:return len(have)==8
        have=nxt


def build(matching_cap=3):
    vertices=tuple(range(8))
    match=list(matchings(vertices))
    four=list(combinations(vertices,4))
    fi={S:i for i,S in enumerate(four)}
    local=[{M:i for i,M in enumerate(matchings(S))} for S in four]
    splits=[]
    for M in match:
        tri=[]
        for j in range(1,4):
            P=(M[0],M[j])
            Q=tuple(e for e in M if e not in P)
            u=fi[tuple(sorted(x for e in P for x in e))]
            v=fi[tuple(sorted(x for e in Q for x in e))]
            tri.append((u,local[u][P],v,local[v][Q]))
        splits.append(tri)
    rows=[sum(1<<j for j,Q in enumerate(match) if connected(P,Q)) for P in match]
    a=match.index(((0,1),(2,3),(4,5),(6,7)))
    b=match.index(((0,7),(1,2),(3,4),(5,6)))

    def independence(forbidden):
        basis={};used=[]
        for i,r in enumerate(rows):
            if rows[forbidden]>>i&1:continue
            while r:
                j=r.bit_length()-1
                if j not in basis:
                    basis[j]=r;used.append(i);break
                r^=basis[j]
        assert len(used)==7
        return used
    I,J=independence(b),independence(a)
    clauses=[]; n=0
    def new():
        nonlocal n
        n+=1;return n
    def xor(x,y):
        z=new()
        clauses.extend(((-x,-y,-z),(x,y,-z),(x,-y,z),(-x,y,z)))
        return z
    L=[new() for i in I];R=[new() for j in J]
    one=new();clauses.append((one,))
    def and2(x,y):
        z=new()
        clauses.extend(((-x,-y,z),(x,-z),(y,-z)))
        return z

    # The reference-reference term is 1; each linear term is zero by
    # compatibility filtering. Even cross-product parity is necessary.
    odd=-one
    assert rows[a]>>b&1
    for i,l in zip(I,L):
        assert not (rows[i]>>b&1)
        for j,r in zip(J,R):
            assert not (rows[a]>>j&1)
            if rows[i]>>j&1:odd=xor(odd,and2(l,r))
    clauses.append((-odd,))

    def profile(ref,gs,coeffs):
        out=[]; memo={}
        for j in range(105):
            key=tuple(l for g,l in zip(gs,coeffs) if rows[g]>>j&1)
            if key not in memo:
                z=-one
                for l in key:z=xor(z,l)
                memo[key]=z
            out.append(-memo[key] if rows[ref]>>j&1 else memo[key])
        return out

    edges=list(combinations(vertices,2))
    allow={e:new() for e in edges}  # true permits X, false permits Y
    if matching_cap == 3:
        for four_edges in match:
            clauses.append(tuple(allow[e] for e in four_edges))
    elif matching_cap == 2:
        for triple in combinations(edges,3):
            if len({x for e in triple for x in e})==6:
                clauses.append(tuple(allow[e] for e in triple))

    support=[[[new() for j in range(3)] for S in four] for _ in range(2)]
    for u,v in zip(*support):
        for i in range(3):
            for j in range(3):
                if i!=j:clauses.append((-u[i],-v[j]))

    for side, prof in enumerate([profile(a,I,L),profile(b,J,R)]):
        for M, parity, tri in zip(match,prof,splits):
            x=[new() for e in M]
            for edge,flag in zip(M,x):
                w=allow[edge]
                clauses.append((-flag,w if side==0 else -w))
            clauses.append((-xor(xor(x[0],x[1]),xor(x[2],x[3])),))
            for j,(u,s,v,t) in enumerate(tri,start=1):
                y=xor(parity,xor(x[0],x[j]))
                clauses.append((-y,*(support[side][u][r] for r in range(3) if r!=s)))
                clauses.append((-y,*(support[side][v][r] for r in range(3) if r!=t)))
    return n,clauses


def main():
    cli=ArgumentParser(description=__doc__)
    cli.add_argument('output',type=Path)
    cli.add_argument('--matching-cap',choices=(2,3,4),type=int,default=3)
    args=cli.parse_args()
    n,clauses=build(args.matching_cap)
    with args.output.open('w') as f:
        f.write(f'p cnf {n} {len(clauses)}\n')
        for c in clauses:f.write(' '.join(map(str,c))+' 0\n')
    print(f'{n} variables, {len(clauses)} clauses')


if __name__=='__main__':main()
