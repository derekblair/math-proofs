from itertools import combinations
for length in range(2,65):
 for a,b in combinations(range(length),2):
  w=[0]*(length+1)
  w[a:a+2]=[2,3]
  gap=b-a-1
  if gap==1:w[b]=1;w[b+1]=3
  else:
   if gap>=2:
    # return walk of length gap using a triangle when odd, else repeated two-steps.
    xs=[3]
    if gap%2:xs.extend([1,2,3])
    xs.extend([1,3]*((gap-(3 if gap%2 else 0))//2))
    w[a+1:b+1]=xs
   w[b+1]=1
  for t in range(a-1,-1,-1):w[t]=1+w[t+1]%3
  for t in range(b+2,length+1):w[t]=1+w[t-1]%3
  assert set(w)<={1,2,3} and all(x!=y for x,y in zip(w,w[1:]))
  ds=[x^y for x,y in zip(w,w[1:])]
  assert (ds[a],ds[b])==(1,2)
  # XOR of all merged twig stem colours equals the boundary XOR.
  z=0
  for x in ds:z^=x
  assert z==w[0]^w[-1]
print('all tracked positions in a corridor up to length 64 preserve proper trunk and distinct directions')
