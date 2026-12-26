import json, pathlib, collections, sys
def euler(A,m):
    E=[1]
    for j in range(1,m+1):
        T=sum(sum(b*A[b] for b in range(1,min(k+1,len(A))) if k%b==0)*E[j-k] for k in range(1,j+1))
        assert T%j==0
        E.append(T//j)
    return E[-1]
R=[0,1]
for b in range(2,16):R.append(euler([2*a for a in R],b-1))
N=euler(R,15)
assert N==1091711076
p=pathlib.Path(sys.argv[1]); h=p
for n in ('SinkRepair','ShortSource','MediumRepair','ScoreSplit','FlexibleMedian','ExteriorInsertion','HeavyPortal','HiddenPortal','HeadPair'):
    h=h/('Peter-Sumner-D17-N26-'+n)
inputs=h/'inputs'
H7=json.loads((inputs/'GROUPS-H7.json').read_text())
M=int(H7['miss']);C=int(H7['passed']);F=N-M-C
assert (F,C,M)==(571589495,113844779,406276802)
s=collections.Counter(); seen=set()
for x in sorted(inputs.glob('GROUPS-H8-*.ndjson')):
    for r in list(map(json.loads,x.read_text().splitlines()))[:-1]:
        assert r['index'] not in seen;seen.add(r['index']);s[r['result']]+=int(r['w'])
assert len(seen)==147 and s['open']+s['pass']==M
accepted=[96312070,36879603,91654618,37671173,5788140,40391207,47187345,10990207,19978977,19299484]
assert s['open']==sum(accepted)
assert sum(r['open'] for r in map(json.loads,(p/'CLOSED.ndjson').read_text().splitlines()))==accepted[-1]
print('RAW',N,'DIRECT',F,'GROUPED≤7',C,'GROUPED8',s['pass'],'H8OPEN',s['open'])
print('DISJOINT REMOVALS',accepted,'REMAINDER',s['open']-sum(accepted))
