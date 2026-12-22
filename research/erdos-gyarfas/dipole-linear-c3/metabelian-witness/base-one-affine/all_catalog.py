from big_catalog import catalog as big
from small_catalog import catalog as small,good
from itertools import product
sets=[]
for i in range(3):sets.append(([(a,b) for a,b in small[i]],[(a,('big',n)) for n,a in enumerate(big(i))]))
for bits in product(range(2),repeat=3):
 n=0;bad=[]
 for (A,a),(B,b),(C,c) in product(*(d[k] for d,k in zip(sets,bits))):
  if not good(A,B,C):bad.append((a,b,c))
  n+=1
 print(bits,n,'bad',len(bad),bad[:10],flush=True)
 assert not bad
