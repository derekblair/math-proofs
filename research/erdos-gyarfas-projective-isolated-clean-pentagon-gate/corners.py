from local import *
import explore
explore.A=P[1]
x=(0,0,0,0,1)
def chain(xs,fs,full=False):
 n=len(fs); assert len(xs)==n+1
 ops=[[(a,b) for a,b,_,_ in explore.meeting(fs[i],fs[i+1],xs[i+1],xs[i],xs[i+2])] for i in range(n-1)]
 for jj in product(*ops):
  priv=[diff(F,(xs[i],xs[i+1])+((jj[i-1][1],) if i>0 else ())+((jj[i][0],) if i<n-1 else ())) for i,F in enumerate(fs)]
  if None in priv:continue
  def rim(l,r):
   b=tuple(t for z in priv[l:r] for t in z)+xs[l:r+1]
   if l:b+=(jj[l-1][1],)
   if r<n:b+=(jj[r-1][0],)
   b+=tuple(third(*p) for p in jj[l:r-1])
   assert len(b)==sum(map(len,fs[l:r]))-2*(r-l-1)
   return b
  if not all(ok(rim(l,r)) for l in range(n) for r in range(l+1,n+1)):continue
  for w in product((False,True),repeat=n):
   z=list(x)
   for i,F in enumerate(w):
    if F:z.extend(priv[i])
   for i,(a,b) in enumerate(jj):
    if w[i] and w[i+1]:z.remove(xs[i+1]);z.append(third(a,b))
    elif w[i]:z.append(a)
    elif w[i+1]:z.append(b)
   if not ok(tuple(z)):break
  else:yield jj
if __name__=='__main__':
 for hi in (7,8,9):
  for i in range(5):
   exact=tuple(x[(i+j)%5] for j in range(5))
   low=[tuple(F for F in face_edge(P[1],exact[j],exact[j+1],exact[j],exact[j+1],high=hi) if len(F)!=5) for j in range(4)]
   n=0;ex=None
   for fs in product(*low):
    rr=next(chain(exact,fs),None)
    if rr is not None:n+=1;ex=ex or (fs,rr)
   print(hi,i,tuple(map(len,low)),n,ex,flush=True)
