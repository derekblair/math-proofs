BAD=(4,8,16,32,64)
words=[()]
counts=[]
for n in range(1,6):
 out=[]
 for w in words:
  for e in ((0,1)if n>1 and (not w or w[-1]==0) else(0,)) if n>1 else (None,):
   W=w+(e,) if e is not None else w
   if all(not any(2+4*r-sum(W[n-r:])<=p<=2+5*r-2*sum(W[n-r:]) for p in BAD) for r in range(1,n+1)):
    out.append(W)
 words=out
 counts.append(len(out))
 if n==4:assert out==[(0,1,0)]
assert counts==[1,2,2,1,0]
bounds=[]
for a in range(1,10):
 for b in range(a,10):
  if a*b<=2*(a+b)-2:bounds.append((a+b,a,b))
assert max(bounds)==(11,2,9)
print('all-P1 induced path counts',counts)
print('maximum permissible join split',max(bounds))
