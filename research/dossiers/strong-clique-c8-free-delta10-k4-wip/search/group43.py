import json,collections,sys
sys.argv=['x','0','0']
src=open('qfilter43b.py').read().split("BV={e:")[0]; exec(src)
d=json.load(open('qfilter43b.json'))
QD={n:(q,cq) for n,q,cq in Qs}
done={}
for l in open('cells43.jsonl'):
    r=json.loads(l); done[(r.get('Q') or r.get('name'), json.dumps(r['F']))]=r.get('status')
grp=collections.Counter(); ex=collections.defaultdict(list)
for name,F in d['open']:
    q,cq=QD[name]; A,ok=analyse(cq) if q==7 else (None,True)
    key=(q,len(cq),A,ok,len(F)); grp[key]+=1; ex[key].append(name)
for k,v in sorted(grp.items()): print(k,v,sorted(set(ex[k]))[:6])
print(list(json.loads(open('cells43.jsonl').readline()).keys()))
