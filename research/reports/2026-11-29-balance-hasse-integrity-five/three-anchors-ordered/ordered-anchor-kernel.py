from functools import cache

def count(s):
 intervals=tuple((lo,hi) for lo in range(s+1) for hi in range(lo+1,s+2))
 n=len(intervals)
 allowed=[tuple(j for j,(r,t) in enumerate(intervals) if l<=r<h<=t) for l,h in intervals]
 @cache
 def rec(i,upper,single):
  if i==n:return 1
  ans=rec(i+1,upper,single)
  if not upper>>i&1:ans+=rec(i+1,upper|1<<i,single|1<<i)
  for j in allowed[i]:
   if not upper>>j&1:ans+=rec(i+1,upper|1<<j,single)
  return ans
 # Singletons processed when their lower slot falls due; existing incoming
 # matching blocks that choice by upper occupancy. Rec does not need 'single'.
 @cache
 def small(i,upper):
  if i==n:return 1
  ans=small(i+1,upper)
  if not upper>>i&1:ans+=small(i+1,upper|1<<i)
  for j in allowed[i]:
   if not upper>>j&1:ans+=small(i+1,upper|1<<j)
  return ans
 return n,len([(i,j) for i in range(n) for j in allowed[i]]),small(0,0),small.cache_info()
for s in range(1,5):print(s,count(s))
