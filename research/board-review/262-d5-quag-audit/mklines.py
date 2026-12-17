import json,sys
d=json.load(open('../grouped-enhanced-d5-certificates.json'));R=d['records']
P=set()
for p,k,W in R:
  for l in range(1,len(p)): P.add(tuple(p[:l]))
with open('/var/tmp/quag_C.txt','w') as f:
  for p,k,W in R: f.write('C %d %s %s %d %s\n'%(len(p),' '.join(map(str,p)),k,len(W),' '.join('%d %s'%(i,v) for i,v in W)))
with open('/var/tmp/quag_R.txt','w') as f:
  for p,k,W in R: f.write('R %d %s\n'%(len(p),' '.join(map(str,p))))
  for p in sorted(P): f.write('R %d %s\n'%(len(p),' '.join(map(str,p))))
print(len(R),len(P))
