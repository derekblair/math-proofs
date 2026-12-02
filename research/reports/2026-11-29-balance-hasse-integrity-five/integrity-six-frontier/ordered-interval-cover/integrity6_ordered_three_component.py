from functools import cache

def count(s):
 intervals=tuple((lo,hi) for lo in range(s+1) for hi in range(lo+1,s+2))
 idx={a:i for i,a in enumerate(intervals)}
 n=len(intervals)
 allowed=[tuple(j for j,(r,t) in enumerate(intervals) if l<=r<h<=t) for l,h in intervals]
 same=[sum(1<<j for j,(r,t) in enumerate(intervals) if l==r) for l,h in intervals]
 masks=[sum(1<<j for j in range(i,n)) for i in range(n+1)]
 paths=[tuple((idx[l,k],idx[k,h]) for k in range(l+1,h)) for l,h in intervals]
 calls=0
 @cache
 def rec(i,occ,ds,ban):
  if i==n:return 1
  def nxt(o,d,b):
   k=i+1
   return rec(k,o&masks[k],d&same[k] if k<n else 0,b&masks[k])
  ans=nxt(occ,ds,ban)
  if not (occ>>i&1):
   # choosing the singleton disallows future diagonal chains that would
   # close the two-interval cover with an existing diagonal on this row.
   ban1=ban
   for a,b in paths[i]:
    if ds>>a&1:ban1|=1<<b
   ans+=nxt(occ,ds,ban1)
  for j in allowed[i]:
   if occ>>j&1:continue
   if j==i:
    if ban>>i&1:continue
    ans+=nxt(occ|1<<j,ds|1<<i,ban)
   else:
    ans+=nxt(occ|1<<j,ds,ban)
  return ans
 return rec(0,0,0,0),rec.cache_info()
for s in range(1,5):print(s,count(s))
