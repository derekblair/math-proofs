from itertools import combinations
S=[];n=0
def fresh():
 global n;n+=1;return n
def add(*X):
 if any(x is True for x in X):return
 U={x for x in X if x is not False}
 assert 0 not in U
 if any(-x in U for x in U):return
 S.append(tuple(sorted(U)))
def neg(x):return not x if isinstance(x,bool)else -x
def conj(a,b):
 if a is True:return b
 if b is True:return a
 if a is False or b is False:return False
 if a==b:return a
 if a==-b:return False
 x=fresh();add(-x,a);add(-x,b);add(-a,-b,x);return x
def disj(Y):
 Y=list(Y)
 if any(x is True for x in Y):return True
 Y=[x for x in Y if x is not False]
 if len(Y)<=1:return Y[0]if Y else False
 v=fresh();add(-v,*Y)
 for q in Y:add(-q,v)
 return v
def atmost(Q):
 Q=list(Q);B=sum(b is True for b in Q)
 if B>=2:add();return
 Q=[q for q in Q if not isinstance(q,bool)]
 if B==1:
  for x in Q:add(-x)
  return
 if len(Q)<6:
  for a,b in combinations(Q,2):add(-a,-b)
 else:
  u=fresh();add(-Q[0],u)
  for y in Q[1:-1]:
   v=fresh();add(-u,v);add(-y,v);add(-u,-y);u=v
  add(-u,-Q[-1])
def exact(Q):
 Q=list(Q);add(*Q);atmost(Q)
