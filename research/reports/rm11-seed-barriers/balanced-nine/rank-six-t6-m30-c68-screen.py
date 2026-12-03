"""Replay the existing exact row-mask atlases at larger G-zero budgets."""
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run, check_output
from itertools import product, permutations, combinations
from collections import defaultdict, Counter
root = Path(__file__).resolve().parent

def replace(s, old, new):
    assert s.count(old) == 1, old
    return s.replace(old, new)

def atlas(td, which):
    s = (root / ('rank-six-t6-m30-c10-' + ('two-h' if which=='high-h' else which) + '.cpp')).read_text()
    s = replace(s, 'k<=6', 'k<=4')
    if which == 'one-h':
        assert s.count('gz<=2') == 2
        s = s.replace('gz<=2','gz<=8')
    else:
        # Only the two-term section is needed; the other two are generated above.
        s = replace(s,'int th=4*wt-88+2*k-9*cc-d;\n        if(th<0||th%3||th/3>8)continue;\n        two.insert({wt,th/3,cc,d});',
                      'for(int gz=0;gz<=8;gz++){int th=4*wt-88+2*k-9*cc-d+gz;\n        if(th<0||th%3||th/3>8)continue;\n        two.insert({wt,th/3,cc,gz,d});}')
        s = replace(s,'for(auto &x:out)cout<<"tuple "<<k<<" "<<x[0]<<" "<<x[1]<<" "<<x[2]<<" 0 0"<<endl;','')
        s = replace(s,'for(auto &x:changed)cout<<"tuple "<<k<<" "<<x[0]<<" "<<x[1]<<" "<<x[2]<<" "<<x[3]<<" 1"<<endl;','')
        s = replace(s,'<<x[3]<<" 2"<<endl;', '<<x[3]<<" "<<x[4]<<endl;')
    if which == 'high-h':
        i=s.index('  set<vector<int>> out;')
        j=s.index('  cout.flush();',i)
        s=s[:i]+'  set<vector<int>> high;\n'+(root/'rank-six-t6-m30-high-h.inc').read_text()+"""
        for(auto &x:high){cout<<"tuple "<<k;for(int n:x)cout<<' '<<n;cout<<'\\n';}
        """+s[j:]
    cpp = Path(td)/f'{which}.cpp'
    cpp.write_text(s)
    exe = cpp.with_suffix('')
    run(['c++','-O3','-std=c++20',str(cpp),'-o',str(exe)], check=True)
    n = 0
    seen = defaultdict(set)
    for line in check_output([str(exe),'8'],text=True).splitlines():
        if line.startswith('mask '):
            l, m = map(int,line.split()[1:])
            seen[l].add(m)
        if line.startswith('tuple '):
            k, wt, b, c, u, d, *terms = map(int,line.split()[1:])
            l = terms[0] if terms else (2 if which == 'two-h' else bool(d))
            assert d in {l+3*e for e in range(l+1)}
            yield k, l, d, u, wt, b, c
            n += 1
    assert n
    if which == 'high-h':
        chi = [[(-1)**((x&a).bit_count()) for x in range(16)] for a in range(16)]
        for l in (3,4):
            brute = set()
            for S in combinations(range(16),l):
                for sig in product((1,-1),repeat=l-1):
                    W = tuple(sum(e*chi[a][x] for e,a in zip((1,)+sig,S)) for x in range(16))
                    brute.add(sum(1<<x for x in range(16) if W[x]%3))
            assert brute == seen[l], (l,len(brute),len(seen[l]))

def sums(V):
    return tuple(map(sum,zip(*V)))

def assignments(v, n):
    return {sums(x) for x in product(set(permutations(v)),repeat=n)} if n else {(0,0,0)}

with TemporaryDirectory() as td:
    D = defaultdict(set)
    for which in ('one-h','two-h','high-h'):
        for k, l, d, u, wt, b, c in atlas(td,which):
            D[k,l,d,u].add((wt,b,c))
    rows = defaultdict(set)
    for y in product(range(4),repeat=4):
        mean = -14+2*sum(y)
        nlow = sum(1<=v<=2 for v in y)
        pp = tuple(sorted(2*abs(sum(y[i]*(-1)**((i & b).bit_count())
                              for i in range(4))) for b in range(1,4)))
        rows[mean,nlow].add(pp)
    assert {k:v for k,v in rows.items() if k[0] in {-14,-10,-6,-2}} == {
        (-14,0):{(0,0,0)},
        (-10,1):{(4,4,4)}, (-10,2):{(0,0,4)},
        (-6,1):{(4,4,8)}, (-6,2):{(0,0,8)},
        (-6,3):{(0,4,4)}, (-6,4):{(0,0,0)},
        (-2,0):{(0,0,12)}, (-2,2):{(0,4,8)},
        (-2,3):{(4,4,4)}, (-2,4):{(0,0,4)},
    }
    ht = {k:tuple(x*x//16 for x in next(iter(rows[-2,k]))) for k in (2,3,4)}
    counts = Counter()
    relaxed = 0
    assert all((6+a)%4 for a in (-3,0,3))
    for ks in ((2,2,2),(2,2,4)):
        E = 14-sum(ks)
        for hs in [(2,), (3,), (4,), (2,2),(2,3),(2,4),(3,3),(3,4),(4,4),(2,2,2),(2,2,3),(2,2,4),(2,3,3),(2,2,2,2)]:
            if sum(hs)>E:
                continue
            profiles = set()
            for H in product(*(set(permutations(ht[h])) for h in hs)):
                ds=sums(H)
                ls=sums(tuple(tuple(int(x!=0) for x in row) for row in H))
                for n2,n3,n4 in product(range(E+1),repeat=3):
                    if n2+2*n3+3*n4 != E-sum(hs):
                        continue
                    # At most 8 mean -6 directions, where all G extras live.
                    if n2+n3+n4>8:
                        continue
                    bs=8-n3-n4
                    for a,b in product(assignments((0,1,1),n2),assignments((0,0,1),n3)):
                        us=tuple(x+y+n4 for x,y in zip(a,b))
                        profiles.add((ls,ds,us,bs))
            hits=set()
            counts[ks] += len(profiles)
            for ls,ds,us,bs in sorted(profiles):
                target=(92,bs,12-len(hs))
                rr=tuple(D[k,l,d,u] for k,l,d,u in zip(ks,ls,ds,us))
                for rows in product(*rr):
                    if sums(rows)==target:
                        hits.add((ls,ds,us,rows))
            # An exact normalized three-term spectrum cannot have three
            # magnitude-two coefficients: the fourth coefficient in their
            # affine plane is 0 or +/-3, but the plane sum must be divisible
            # by 4 (it is four times an integral signed coset sum).
            relaxed += len(hits)
            hits = {x for x in hits if (3,12) not in zip(x[0],x[1])}
            assert not hits, (ks,hs,hits)
            print(ks,hs,len(profiles),'excluded',flush=True)
    assert relaxed == 2
    print('profiles', dict(counts), 'two relaxed survivors violate mod 4')
