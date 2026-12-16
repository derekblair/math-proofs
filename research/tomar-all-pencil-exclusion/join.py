#!/usr/bin/env python3
"""Exact join of finite census certificates; does not rerun the geometric solver."""
from pathlib import Path
from collections import Counter
import hashlib,json,re,sys,tarfile
import base64,gzip,subprocess
A=Path(sys.argv[1]).resolve(); R=Path(sys.argv[2]).resolve()
PINS=Path(__file__).resolve().parent
sha=lambda b:hashlib.sha256(b).hexdigest()
un=lambda b:[json.loads(s) for s in b.splitlines() if s.startswith(b'{"packet"')]
P={}
s1dir=A/'tomar-stabilizer-one-3014656-3095136'
sibling={'Low-Stabilizer-Master-Inventory':'tomar-stabilizer-master-inventory',
         'All-Stabilizer-Two-Packets-Audited':'tomar-stabilizer-two-exhaustion',
         'All-Stabilizer-Four-Packets-Excluded':'tomar-stabilizer-four-exhaustion',
         'All-Stabilizer-Three-Packets-Excluded':'tomar-stabilizer-three-exhaustion',
         'All-High-Stabilizer-Packets-Excluded':'tomar-high-symmetry-finish',
         'Trivial-3014656-3047424-Exact-Block':s1dir.name}
selected={'All-Stabilizer-Three-Packets-Excluded':['C22.log','C152.log','C1168.log'],
          'Full66-Projected-Support-Record':['CANON-RAW.log','FULL.log'],
          'Two-More-High-Stabilizer-Packets':['PACKET1.log','PACKET2.log'],
          'Four-Remaining-High-Stabilizer-Packets-Excluded':['PACKET3.log','PACKET4.log','PACKET5.log','PACKET6.log'],
          'Maximal-Stabilizer-Packet-Excluded':['FRONTIER.log']}
prefix={n:sha((A/d/'TRANSCRIPTS.sha256').read_bytes())
 for n,d in [('s3','tomar-stabilizer-three-exhaustion'),('highA','tomar-high-stabilizer-exact-packets'),('highB','tomar-last-four-high-stabilizer-packets')]}
def archive(stem,pin):
    data={}
    if stem in sibling:
        d=A/sibling[stem]
        data={p.relative_to(d).as_posix():p.read_bytes() for p in d.rglob('*') if p.is_file()}
    for n in selected.get(stem,[]):
        data[n]=gzip.decompress(base64.b64decode((PINS/(n+'.gz.b64')).read_bytes()))
        if n.startswith('C') and n not in ('CANON-RAW.log',):d='tomar-stabilizer-three-exhaustion'
        elif n.startswith('PACKET') and n[6] in '3456':d='tomar-last-four-high-stabilizer-packets'
        elif n.startswith('PACKET') or n=='FRONTIER.log':d='tomar-high-stabilizer-exact-packets'
        else:d=None
        if d:
            pins={r.split()[1].removeprefix('./'):r.split()[0] for r in (A/d/'TRANSCRIPTS.sha256').read_text().splitlines()}
            assert sha(data[n])==pins[n],(d,n)
    return data
full=(R/'FULL-MASTER.log').read_bytes()
lines=[s for s in full.splitlines(keepends=True) if s.startswith(b'{"packet"')]
master=[json.loads(s) for s in lines]; assert len(master)==226694
system=json.loads(full[len(b''.join(lines)):])
assert system['result']['fullCount']==3177800
J=Counter(); L=Counter(); M=Counter()
edges=[(a,b) for a in range(9) for b in range(a+1,9) if a//3!=b//3]
fullBlocks={sum(1<<i for i,(a,b) in enumerate(edges) if g not in (a//3,b//3)) for g in range(3)}
assert len(fullBlocks)==3 and all(mask.bit_count()==9 for mask in fullBlocks)
for d in master:
    k=tuple(sorted(d['packet'])); p,q,r=k; h=d['automorphism']; 
    assert k not in P and min(k)>0 and p&q==q&r==r&p==0 and p|q|r==2**27-1
    assert all(x.bit_count()==9 and x not in fullBlocks for x in k) and 1296%h==0
    P[k]=d; J[h]+=1; M[h]+=d['n'];L[h]+=d['literal']
    assert d['literal']>0 and d['n']>0
for h in J:
    z=system['result']['inventory'][str(h)];assert (J[h],M[h],L[h])==(z['packets'],z['charts'],z['literal'])
assert list(sorted(J))[:4]==[1,2,3,4] and 5 not in J
for k in (1,2,3,4):
    expected={1:(223510,3095136,12380544),2:(2847,62643,493448),3:(101,2486,26696),4:(170,12435,192328)}[k]
    assert (J[k],M[k],L[k])==expected
assert sum(J[k] for k in J if k>=6)==66 and sum(M[k] for k in M if k>=6)==5100
def select(ks):
    return b''.join(l for d,l in zip(master,lines) if d['automorphism'] in ks)
low=archive('Low-Stabilizer-Master-Inventory','feea4de6630dfea3054119344f5745637ee2bf8553507d75981e3a5210d0ba56')
assert (R/'full-master.js').read_bytes()==low['inventory.js'].replace(b'if(chart.automorphism===3 || chart.automorphism===4)',b'if(true)')
tail=full[len(b''.join(lines)):]
assert select({3,4})+tail==low['INVENTORY.log']
assert sha(select({1})+tail)=='346d583326f04a29eaaf7c4c50aa10cd19689e25180dc1abe149819af230677f'
roots=[A/'tomar-trivial-first-16384']+[p for p in A.glob('tomar-stabilizer-one-*') if re.fullmatch(r'tomar-stabilizer-one-\d+-\d+',p.name)]
receipts=[(json.loads(p.read_bytes()),p) for root in roots for p in root.rglob('s1-*.done.json')]
receipts.sort(key=lambda t:t[0]['key']['lo'])
edge=0;c1=Counter();sig=[]
for d,p in receipts:
    k=d['key']; a,b=k['lo'],k['hi']; assert edge==a<b and k['scope']=='tomar-trivial-v1'
    assert k['master']=='346d583326f04a29eaaf7c4c50aa10cd19689e25180dc1abe149819af230677f'
    t=json.loads((p.parent/f's1-{a}-{b}.{d["attempt"]}.start.json').read_bytes())
    assert t['key']==k and t['attempt']==d['attempt']
    assert len(k['source'])==7 and all(sha((s1dir/n).read_bytes())==h for n,h in k['source'])
    z=d['summary'];assert z['charts']==b-a==z['pre']+z['empty']+z['nonempty']
    assert z['exteriors']==z['cover']+z['inside']+z['support'] and not z['survivors'] and not d['hard']
    sig.append([a,b,d['manifestSHA256'],d['stdoutSHA256']]);edge=b;c1.update(z)
assert edge==M[1] and len(receipts)==3025
P[1]=dict(c1); sig1=sig
common=None
for h,stem,pin in [(2,'All-Stabilizer-Two-Packets-Audited','cfdec70cb20f24b6031843d781b1b1e0c84f3ca2fe61b9101542ccbf730196eb'),(4,'All-Stabilizer-Four-Packets-Excluded','9293b90051fb9dd6faa654444241d302b2df97bf4a9a5bf8589d9362591213dc')]:
    d=archive(stem,pin); k=f's{h}'
    assert b''.join(l+b'\n' for l in d[f'S{h}-MASTER.log'].splitlines() if l.startswith(b'{"packet"'))==select({h})
    if common is None:common={n:d[n] for n in ('affine.js','project.js','grid-order.js','generic-chart.js')}
    else:assert all(d[n]==v for n,v in common.items())
    raw=(R/k/'FULL.manifest').read_bytes(); assert sha(raw)==d['FULL-MANIFEST-SHA256'].split()[0].decode()
    rr=raw.splitlines(keepends=True); z=[json.loads(x) for x in rr]; assert len(z)==M[h]
    expect=[tuple(row['packet']) for row in master if row['automorphism']==h for _ in range(row['n'])]
    assert [tuple(obj['packet']) for obj in z]==expect
    assert len({obj['id'] for obj in z})==len(z)
    for i,obj in enumerate(z):
        q=','.join(map(str,obj['packet']))
        assert obj['i']==obj['rank']==i and obj['id']==sha(f'tomar-{k}-v1:{q}:{obj["ordinal"]}\n'.encode())
        assert obj['length']==P[tuple(sorted(obj['packet']))]['n']
    j=0; cens=Counter(); sig=[]
    for line in d['RANGES.txt'].splitlines():
        a,b=map(int,line.split());assert j==a<b; j=b
        rec=json.loads(d[f'receipts/{k}-{a}-{b}.done.json']); key=rec['key']
        assert key['scope']==f'tomar-{k}-v1' and (key['lo'],key['hi'])==(a,b)
        assert key['master']==sha(d[f'S{h}-MASTER.log'])
        assert len(key['source'])==7
        for name,pin in key['source']:assert sha(d[name])==pin
        start=json.loads(d[f'receipts/{k}-{a}-{b}.{rec["attempt"]}.start.json'])
        assert start['key']==key and start['attempt']==rec['attempt']
        assert rec['manifestSHA256']==sha(b''.join(rr[a:b]))
        ss=rec['summary']
        assert ss['charts']==b-a==ss['pre']+ss['empty']+ss['nonempty']
        assert ss['exteriors']==ss['cover']+ss['inside']+ss['support'] and not ss['survivors'] and not rec['hard']
        cens.update(ss);sig.append([a,b,rec['manifestSHA256'],rec['stdoutSHA256']])
    assert j==M[h]
    out=json.loads(d['RESULTS.log']); assert not out['gaps'] and out['allExcluded']
    assert out['census']==cens and out['done']==len(sig) and out['scopeDigest']==sha(json.dumps(sig,separators=(',',':')).encode())
    P[h]=dict(cens)
s1source=archive('Trivial-3014656-3047424-Exact-Block','d4a3e09d91a17a6cff1a280c6a3be026da7829463d80164090957572046573a0')
for name in ('affine.js','project.js','grid-order.js'):assert common[name]==s1source[name]
def triples(items):return {tuple(sorted(z['packet'])):z for z in items}
def audited(rows,keys,projected=None):
    packets={}
    for d in rows:
        if 'charts' not in d:continue
        p=tuple(sorted(d['packet'])); assert p in keys and p not in packets
        assert d['charts']==P[p]['n'] and d['physical']==P[p]['literal']
        pre=d.get('preAffineRejected',0)
        assert pre+int(d['empty'])+int(d['chartsPositive'])==d['charts']
        assert d['ext']==d['supportRejected']+d['insideRejected']+d['coverRejected'] and d['survivors']==0
        if projected is not None:assert pre==len(projected[p]['flags'])
        packets[p]=d
    assert packets.keys()==keys
    return packets
a3=archive('All-Stabilizer-Three-Packets-Excluded','d3eb0519daafe23c6a2cefc8dc8d173a2d490204d765c6a85ea165c624a1b714')
assert a3['INVENTORY.log']==low['INVENTORY.log'] and a3['PROJECT6.log']==low['PROJECT6.log']
pr3=triples(un(a3['PROJECT6.log']));keys3={p for p in P if isinstance(p,tuple) and P[p]['automorphism']==3}
assert pr3.keys()==keys3 and len(pr3)==101
for p,d in pr3.items():
    assert d['n']==P[p]['n'] and d['physical']==P[p]['literal'] and d['automorphism']==3
    assert all(z['missing']>0 for z in d['flags'])
z3=audited(sum([un(a3[k]) for k in ('C22.log','C152.log','C1168.log')],[]),keys3,pr3)
P[3]=dict(charts=sum(z['charts'] for z in z3.values()),exteriors=sum(z['ext'] for z in z3.values()),survivors=0)
f=archive('Full66-Projected-Support-Record','0e211e3eb62006e07791a7e526baf12dcc0305c5b282d4502101ab3c5225bfd6')
pr6=triples(un(f['FULL.log'])); raw6=triples(un(f['CANON-RAW.log']))
keys6={p for p in P if isinstance(p,tuple) and P[p]['automorphism']>=6}
assert len(pr6)==66 and pr6.keys()==raw6.keys()==keys6
for p,d in pr6.items():
    assert all(d[k]==P[p][k]==raw6[p][k] for k in ('n','automorphism')) and d['physical']==P[p]['literal']
    assert all(z['missing']>0 for z in d['flags'])
    assert len({z['ordinal'] for z in d['flags']})==len(d['flags'])
    assert len(d['flags']) in (0,d['n'])
projected={p for p,d in pr6.items() if d['flags']}
small={p for p,d in pr6.items() if not d['flags'] and d['n']<=40}
large=keys6-(small|projected)
assert (len(projected),len(small),len(large))==(21,38,7)
assert [sum(P[p]['n'] for p in q) for q in (projected,small,large)]==[106,312,4682]
a6=archive('All-High-Stabilizer-Packets-Excluded','ab8311ddd68ab42fe87f73a2a3ba11cee5b580159183fc5c51b19d077ed88b02')
assert triples(un(a6['BASE.log'])).keys()==projected|small
sm=audited(sum([un(a6[k]) for k in ('CHECK-2.log','CHECK-4.log','CHECK-8-40.log')],[]),small)
b1=archive('Two-More-High-Stabilizer-Packets','341fb46acafdd879b9b211690c680d732691c31acdfd2b5add20b30436e5e521')
b2=archive('Four-Remaining-High-Stabilizer-Packets-Excluded','6b135ab7b12fd703a1791d7e510804cfee7bdb05b496c2a8ffcf86ae0f56e3a5')
b3=archive('Maximal-Stabilizer-Packet-Excluded','156e460945ecde0500d06fa6854eac3cad9531d56e972e7ab660a0a442a0de2e')
lg=audited(sum([un(k[v]) for k in (b1,b2,b3) for v in k if re.fullmatch(r'PACKET\d+\.log|FRONTIER\.log',v)],[]),large)
P[6]=dict(charts=sum(P[p]['n'] for p in keys6),exteriors=sum(v['ext'] for v in [*lg.values(),*sm.values()]),survivors=0)
certs=[P[k] for k in [1,2,3,4,6]]
assert sum(z['charts'] for z in certs)==3177800
print(json.dumps(dict(charts=3177800,packets=226694,stabilizers=dict(J),certificates={k:P[k] for k in [1,2,3,4,6]},highPartition=[106,312,4682],joinedSurvivors=0,siblingTranscriptPins=prefix, sizeOneReceiptDigest=sha(json.dumps(sig1,separators=(',',':')).encode())),indent=2,sort_keys=True))
