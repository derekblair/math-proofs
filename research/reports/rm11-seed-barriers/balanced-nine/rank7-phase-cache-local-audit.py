import random
R=random.Random(7157)
N=2**32-1
X=[sum(1<<j for j in range(32) if ((j&i).bit_count()&1)) for i in range(32)]
for case in range(5000):
 f=R.getrandbits(32)
 bits=[b for b in range(32) if (f>>b)&1];R.shuffle(bits);bits=bits[:R.randrange(0, min(5,len(bits))+1)]
 extra=sum(1<<b for b in bits)
 core=R.getrandbits(32)&f&~extra
 def compare(sig):
  vals=[(f.bit_count()-2*(f&(sig^c)).bit_count())%3 for c in X]
  return tuple(sum(1<<j for j,v in enumerate(vals) if v==k) for k in (1,2))
 p,n=compare(core)
 e=0
 for i in range(1<<len(bits)):
  if i:
   y=bits[(i&-i).bit_length()-1]
   m=(X[y]^N) if e>>y&1 else X[y]
   s=m^N;z=N^(p|n)
   p,n=(z&s)|(n&m),(z&m)|(p&s)
   e^=1<<y
  assert (p,n)==compare(core|e)
print('VERIFIED all Gray states of 5000 random signed fixtures against scalar Fourier sums')
