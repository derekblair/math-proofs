from pathlib import Path
import json,re
def parse(f,expected):
 s=Path(f).read_text()
 assert all(x in s for x in ['Fano flag positive signed typed-completion passes mode 0','Fano flag positive signed typed-completion passes mode 1','PASS scoped packet and typed completion replay 9-9-10-10'])
 out=[]
 for j in range(2):
  P=[(w,int(raw),int(u),h) for w,raw,u,h in re.findall(rf'^9-9-10-10 statuses (\d+) packet mode {j} raw (\d+) .* unique (\d+) sha256 ([0-9a-f]{{64}})$',s,re.M)]
  Q=[(w,json.loads(b)) for w,b in re.findall(rf'^9-9-10-10 statuses (\d+) completion mode {j} (\{{.*\}})$',s,re.M)]
  W=[(w,int(b)) for w,b in re.findall(rf'^sketch (\d+) {j} \d+ (\d+)$',s,re.M)]
  assert len(P)==len(Q)==len(W)==len(expected) and {w for w,*_ in P}=={w for w,*_ in Q}=={w for w,*_ in W}==expected
  assert all(not v['cap'] and not v['whole'] for w,v in Q)
  out.append((P,Q,W))
 assert out[0][0]==out[1][0] and out[0][2]==out[1][2]
 assert all(raw==skeleton[w][0] and skeleton[w][1]>0 for w,raw,_,_ in out[0][0])
 reps=[(w,int(u)) for w,u in re.findall(r'^9-9-10-10 statuses (\d+) fixed-exception signed-isomorphism reps (\d+)$',s,re.M)]
 assert len(reps)==len(expected) and {w for w,u in reps}==expected
 print(f,len(expected),sum(t[1] for t in out[0][0]),sum(t[1] for t in out[0][2]),sum(t[2] for t in out[0][0]),sum(t[1] for t in reps),[sum(v['nodes'] for w,v in q) for p,q,d in out],max(v['max'] for p,q,d in out for w,v in q))
 return out
pull=lambda f:set(Path(f).read_text().strip().split(','))
skeleton={w:(int(a),int(b)) for w,a,b in re.findall(r'^(\d{6}) (\d+) (\d+) \d+$',Path('SKELETON-309.log').read_text(),re.M)}
a,b,c=pull('STATUS-DONE71.csv'),pull('STATUS-PROJECT15.csv'),{'000000'}
assert len(a|b|c)==87 and not ((a|b|c)&pull('STATUS-EASY80.csv'))
parse('PACKET-DONE71.log',a);parse('PACKET-PROJECT15.log',b)
assert parse('PACKET-INDEPENDENT-E.log',c)==parse('PACKET-INDEPENDENT-TIGHT.log',c)
print('861 of 973 exceptional typed words excluded, 112 remaining')
