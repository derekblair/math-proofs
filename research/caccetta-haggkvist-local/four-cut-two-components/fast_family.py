from family import *
l=len(T); full=(1<<l)-1
eye={t:i for i,t in enumerate(T)}
N=[sum(1<<j for j,u in enumerate(T)if compat(t,u))for t in T]
positions=[sum(1<<p for p in range(4)if v)for v in [None]] if False else [sum(1<<p for p in range(4)if t[p])for t in T]
@lru_cache(None)
def coverage(x):
 if not x:return 0
 a=x&-x
 return positions[a.bit_length()-1]|coverage(x^a)
@lru_cache(None)
def common(x):
 if not x:return full
 a=x&-x
 return N[a.bit_length()-1]&common(x^a)
def sub(x):
 while x:
  yield x
  x=(x-1)&X if False else 0
def masks(x,a):
 y=x
 while True:
  r=a|y
  if coverage(r)==15:yield r
  if not y:break
  y=(y-1)&x
def actual(x):return tuple(T[i]for i in range(l)if x>>i&1)
def families(k):
 for rs in cliques([],k):
  rs=[1<<eye[r]for r in rs];allr=sum(rs)
  allowed=[common(allr^r)&~(r+(r-1)) for r in rs]
  def rec(i,chosen,c):
   if i==k:
    yield tuple(actual(x)for x in chosen);return
   for a in masks(allowed[i]&c,rs[i]):
    yield from rec(i+1,chosen+[a],c&common(a))
  yield from rec(0,[],full)
if __name__=='__main__':
 for k in (3,4,5,6):
  a=list(families(k)); print(k,len(a),flush=True)
