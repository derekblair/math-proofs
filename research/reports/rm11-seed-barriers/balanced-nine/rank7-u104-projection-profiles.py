from itertools import product
D=[{(0,0,0,0,0)}]+[set() for _ in range(16)]
for e in range(1,17):
  for s in range(1,16):
    b=s.bit_count()
    k=3 if b==1 else b-1
    if k>e:continue
    for m,*x in D[e-k]:
      y=[x[j]+(1-(s>>j&1)) for j in range(4)]
      D[e].add((m+1,*sorted(y)))
low={1:{17,20,23,26},2:{13,16,19,22,25,28},3:{12,15,18,21,24,27,30},
     4:{11,14,17,20,23,26,29}}
def mincost(w):
  if w==0: return 12
  return next(d for d in range(1,13) if d%3==2*w%3 and (d not in low or w in low[d]))
for q in range(18,5,-1):
  ws={(q-a,q-b,q-c,q-d) for m,a,b,c,d in D[21-q] if m<=q}
  cases=[]
  for w in sorted(ws):
    mins=[mincost(a) for a in w]
    for ex in product(range(1+(12-sum(mins))//3),repeat=4):
      k=tuple(x+3*y for x,y in zip(mins,ex))
      if sum(k)>12 or any(w[i]==w[i+1] and k[i]<k[i+1] for i in range(3)): continue
      cases.append((q,*w,*k))
  print(q,len(ws),len(cases),cases)
  open(f'q{q}-u104-explore.txt','w').write(''.join(' '.join(map(str,x))+'\n' for x in cases))
