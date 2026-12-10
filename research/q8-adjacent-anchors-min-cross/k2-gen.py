exec(open('min-cross-closed.py').read())
C={edge(0,1),edge(2,0),edge(4,0),edge(8,0),edge(16,0),edge(32,96),edge(64,96)}
D=d(C);ds=sorted(D);os=sorted(set(sq)-D);allH=sorted(allH)
ii={s:i for i,s in enumerate(ds+os)}
ms=[sum(1<<ii[s] for s in H) for H in allH]
piv={}
outs=set()
for m in ms:
 while m and (m&-m).bit_length()-1<len(ds):
  p=(m&-m).bit_length()-1
  if p in piv:m^=piv[p]
  else:piv[p]=m;break
 else:
  if m:outs.add(m>>len(ds))
assert len(piv)+len(outs)<=len(ms)
with open('k2.in','w') as f:
 print(len(os),len(outs),file=f)
 for m in sorted(outs):
  t=[i for i in range(len(os)) if m>>i&1]
  print(len(t),*t,file=f)
with open('k2-os.txt','w') as f:
 for s in os:print(*s,file=f)
