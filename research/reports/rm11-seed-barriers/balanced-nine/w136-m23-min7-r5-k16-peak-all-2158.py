from collections import Counter
def H(v):return [sum(t*(-1)**((x&y).bit_count()%2) for x,t in enumerate(v))for y in range(len(v))]
P=(6,-2,-10,-18)
tot=Counter()
for extra in sorted(set(range(32))-set((0,1,2,4,8,16))):
 V=[int(x in {0,1,2,4,8,16,extra})for x in range(32)]
 F=[(-y+1)%3-1 for y in H(V)];A=[4*v for v in H(F)]
 peak=max(range(32),key=lambda y:abs(A[y]));M=A[peak]
 assert M in (52,60)
 f=[a*(-1)**((x&peak).bit_count()%2)for x,a in enumerate(F)];A=[A[x^peak]for x in range(32)]
 U=4*sum(bool(a)for a in f)
 r=[]
 for z in range(1,32):
  for b in (4,6):
   for neg in (0,1):
    t=2*(b-2*neg)-14
    for h in (0,1):
     sign=1-2*h
     v=-sign*A[z]+3*t
     if v not in P:continue
     Z=4*sum(a==0 and (x&z).bit_count()%2!=h for x,a in enumerate(f))
     for w in (20,23):
      up=Z-(16-b);delta=96-2*(36+4*w-U)
      if 3*up>=delta:r.append((w,b,neg,h,z))
 if U==92:
  assert not any(w==20 for w,*_ in r)
  assert all((128-U)//2-16+b < 32-2*(36+80-U)//3 for b in (4,6))
 tot[U]+=1
assert tot=={68:6,92:20}
print('All twenty unit-sign weight-92 charts fail at sixteen and budget 20.')
