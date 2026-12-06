from resultant import *
from sympy import cancel, fraction
expected=([38,26,38],[32,44,44])
for idx,w in enumerate(('20101201021021210210102102120121','10101201210102102012102101020120')):
 L=trace(tuple(map(int,w))); roots=[set() for _ in range(3)]
 for i,j in combinations(range(len(w)),2):
  h,a,b,A=L[i];k,c,d,B=L[j]
  if h!=k:continue
  diff=minus(A,B)
  R=[]
  for u,(x,y) in enumerate(zip((b,a,a+b),(d,c,c+d))):
   form={k:n for k,n in univ_const(diff,u).items() if n}
   lo=min(x,y,*form)
   f=sum(n*X**(k-lo) for k,n in form.items())
   g=X**(x-lo)-X**(y-lo)
   if not g and not possible(tuple(filter(None,(norm(form),)))):break
   root=cancel(-f/g) if g else None
   if g:
     n,d=fraction(root)
     assert Poly(n*g+d*f,X,domain='ZZ').is_zero
     # Critical specialization check: reduced denominator divides original.
     Poly(g,X,domain='ZZ').exquo(Poly(d,X,domain='ZZ'))
   R.append(root)
  else:
    for a,b in zip(roots,R):
      if b is not None:a.add(b)
 counts=list(map(len,roots))
 assert counts==expected[idx]
 print(w,counts)
