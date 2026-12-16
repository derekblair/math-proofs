exec(open('orbit.py').read().split('G=[reflect(r) for r in PP]')[0])
all_proj=[v for v in (tuple(i//3**j%3 for j in range(6)) for i in range(1,729))
          if next(x for x in v if x)==1]
sing=[v for v in all_proj if B(v,v)==0]
C=[tuple(map(int,x.split())) for x in Path('orbit0.txt').read_text().splitlines()]
ALL=[tuple(map(int,x.split())) for x in Path('cocliques.txt').read_text().splitlines()]
for S in ALL:
    orth=[u for u in sing if all(not B(u,P[v]) for v in S)]
    assert (len(orth)==4)==(S in C)
    if len(orth)==4:
        assert all(not B(u,v) for u in orth for v in orth)
        assert tuple(i for i,v in enumerate(P) if all(not B(u,v) for u in orth))==S
N=[tuple(int(i!=j and not B(u,v)) for j,v in enumerate(P)) for i,u in enumerate(P)]
for i,row in enumerate(Path('geo-orbits.txt').read_text().splitlines()):
    _,_,*z=map(int,row.split());rows=[C[j] for j in z]
    assert set.union(*(set(r) for r in rows))==set(range(117))
    assert all(sum(N[v][x] for x in Q)==(0 if S==Q else 3)
               for S in rows for v in S for Q in rows)
    sg={u for u in sing if any(all(not B(u,P[v]) for v in S) for S in rows)}
    if i==2:assert len(sg)==13 and all(not B(u,v) for u in sg for v in sg)
    Path('geo'+str(i)+'.txt').write_text('\n'.join(' '.join(map(str,r)) for r in rows+N)+'\n')
print('PASS geometric coclique type and seven equitable representative consistency checks')
