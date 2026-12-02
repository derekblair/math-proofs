from functools import cache

def count(s):
 intervals=tuple((lo,hi) for lo in range(s+1) for hi in range(lo+1,s+2))
 n=len(intervals)
 allowed=[tuple(j for j,(r,t) in enumerate(intervals) if l<=r<h<=t) for l,h in intervals]
 mask=[sum(1<<j for j in range(i,n)) for i in range(n+1)]
 @cache
 def rec(i,occ,prev,reach):
  if i==n:return 1
  l,h=intervals[i]
  def nxt(o,d,r):
   k=i+1
   ell=intervals[k][0] if k<n else s+1
   return rec(k,o&mask[k],d if ell==l else -1,tuple(x if x>=ell else -1 for x in r))
  ans=nxt(occ,prev,reach)
  if not (occ>>i&1) and reach[h]<l:
   # This singleton covers older, strictly larger targets, not itself.
   r=[max(x,h) if i1>h and x>=l else x for i1,x in enumerate(reach)]
   r[h]=max(r[h],prev)
   ans+=nxt(occ,h,tuple(r))
  for j in allowed[i]:
   if occ>>j&1:continue
   if j==i:
    if reach[h]>=l:continue
    r=tuple(max(x,h) if i1>h and x>=l else x for i1,x in enumerate(reach))
    ans+=nxt(occ|1<<j,h,r)
   else:
    ans+=nxt(occ|1<<j,prev,reach)
  return ans
 return rec(0,0,-1,(-1,)*(s+2)),rec.cache_info()
if __name__=="__main__":
 for s in range(1,5):print(s,count(s),flush=True)
