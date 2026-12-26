"""Audit the frozen staged width-23 no-size-eleven receipt, not a Lean check."""
from pathlib import Path
from collections import defaultdict
import hashlib,re,subprocess,sys
P=Path
B=P('REP-ENHANCED-0115-BASE.roster')
S=P('REP-ENHANCED-0115-SUPP.roster')
N=P('REP-ENHANCED-0115-PENDING.roster')
K=P('REP-ENHANCED-0115-CHUNKS.roster')
pat=r'^inputs (\d+) combinations (\d+) profiles (\d+) triples (\d+) sixes (\d+) unresolved (\d+) digest (\d+)$'
def terminal(p,n):
    r=re.search(pat,p.read_text(),re.M) if p.is_file() else None
    if not r:return None
    a,b,c,d,e,u,_=map(int,r.groups());assert (a,c)==(n,d+e+u),p
    return c,u
def shard_rows(p):
    with p.open() as f:
        hdr=re.fullmatch(r'key (\d+) pairs (\d+) six (\d+) residual (\d+) digest (\d+)\n',f.readline())
        assert hdr,p
        key,n,s,r,h=map(int,hdr.groups());assert n==s+r,p
        pairs=[tuple(map(int,x.split())) for x in f]
        assert len(pairs)==r and all(len(x)==2 for x in pairs),p
    return key,n,pairs
def atlas_len(a):
    n=P(f'atlas/ATLAS{a}.bin').stat().st_size;assert n%a==0
    return n//a
def ck_input(p,w):
    rows=p.read_text().splitlines()
    assert rows[0].startswith('key ')
    a,b=map(int,w.split('x')); A=atlas_len(a);C=27*atlas_len(b)
    out=[tuple(map(int,x.split())) for x in rows[1:]]
    assert len(out)==len(set(out)) and all(0<=a<A and 0<=b<C for a,b in out),p
    return out
def roster(p):
    lines=[x.split() for x in p.read_text().splitlines()]
    out={n:(int(c),h) for n,c,h in lines};assert len(out)==len(lines)
    return out
def freeze(p,count,h):
    assert hashlib.sha256(p.read_bytes()).hexdigest()==h,p
    assert len(p.read_bytes().splitlines())==count+1,p
selected={(w,int(k)):int(n) for w,k,n,_ in map(str.split,P('SELECT23-FINAL.txt.roster').read_text().splitlines())}
ranges=defaultdict(list); raw={};n_pairs=0
for w,k,lo,hi in map(str.split,P('FRESH23-PLAN-ALL.txt').read_text().splitlines()):
    k,lo,hi=map(int,(k,lo,hi)); p=P(f'check23-no11-{w}/{k}-{lo}-{hi}.log')
    key,n,rows=shard_rows(p); assert key==k
    a,b=map(int,w.split('x')); assert all(lo<=i<hi and 0<=j<27*atlas_len(b) for i,j in rows)
    ranges[w,k].append((lo,hi,n));n_pairs+=n
    if rows:assert p not in raw;raw[p]=(w,len(rows))
assert set(ranges)==set(selected) and len(ranges)==591 and n_pairs==18312136276
for (w,k),v in ranges.items():
    rows=sorted(v);a=int(w.split('x')[0])
    assert rows[0][0]==0 and rows[-1][1]==atlas_len(a) and all(x[1]==y[0] for x,y in zip(rows,rows[1:]))
    assert sum(x[2] for x in rows)==selected[w,k]
assert sum(n for w,n in raw.values())==565165
direct_checked=set()
for p in sorted(P('fresh23-rosters').glob('*.paths')):
    source=[P(x) for x in p.read_text().splitlines()]
    assert len(set(source))==len(source) and all(x in raw for x in source)
    q=terminal(P('completion23-fresh')/(p.stem+'.log'),sum(raw[x][1] for x in source))
    if q is not None and q[1]==0:
        assert not direct_checked.intersection(source)
        direct_checked.update(source)
rows=[(w,P(p),int(flag)) for w,p,flag in map(str.split,B.read_text().splitlines())]
assert len(rows)==len(raw) and {p for w,p,flag in rows}==set(raw)
assert all(w==raw[p][0] and flag in (0,1) and (flag==0 or p in direct_checked) for w,p,flag in rows)
supmap={P('orbit-reps23-chunks'):roster(P('REP-ORBITS-CHUNKS23.roster')),P('enhanced-reps23-chunks'):roster(P('REP-ENHANCED-LIVE-CHUNKS23.roster'))}
sup_seen=set()
for w,pp,flag in map(str.split,S.read_text().splitlines()):
    p=P(pp); assert flag=='2' and p not in sup_seen;sup_seen.add(p)
    assert p.name.startswith(w+'-') and p.parent in supmap
    c,h=supmap[p.parent][p.stem];freeze(p,c,h); assert len(ck_input(p,w))==c
    t=terminal(p.parent/'results'/(p.stem+'.log'),c);assert t is not None and t[1]==0,p
assert len(sup_seen)==141
x=subprocess.run(['./rep-pair-enhanced-supp23'],input=B.read_bytes()+S.read_bytes(),capture_output=True,check=True)
assert x.stdout==N.read_bytes() and x.stderr==P('REP-ENHANCED-0115-AUDIT.log').read_bytes()
expected=defaultdict(list)
for w,p,i,j in map(str.split,N.read_text().splitlines()):
    assert P(p) in raw and raw[P(p)][0]==w
    expected[w].append((int(i),int(j)))
assert {k:len(v) for k,v in expected.items()}=={'8x8':21656,'9x7':107310,'9x8':4416}
seen=defaultdict(list); tc=tin=tp=0; missing=[]
for row in K.read_text().splitlines():
    name,sz,h=row.split();n=int(sz);w,index=name.split('-'); d=P('enhanced-0115-chunks')
    assert int(index)==len(seen[w])//256
    p=d/(name+'.input');freeze(p,n,h)
    seen[w].extend(ck_input(p,w))
    t=terminal(d/'results'/(name+'.log'),n)
    if t is None:missing.append(name);continue
    assert t[1]==0,(name,t)
    tc+=1;tin+=n;tp+=t[0]
assert dict(seen)==dict(expected) and len(K.read_text().splitlines())==523
print(f'fresh keys=591 pair checks={n_pairs} residuals=565165 prior_direct_files={sum(flag for _,_,flag in rows)} supplement_batches=141')
print(f'fresh terminal chunks={tc}/523 pair representatives={tin}/133382 third profiles={tp} missing={len(missing)} unresolved=0')
if '--partial' not in sys.argv:assert not missing and tc==523 and tin==133382
