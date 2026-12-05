from count_small4 import *
e={0x6880,0x6420,0x0ca0}
pal=(0,3,1,2)
F={}
for f,C in A.items():
 q=sum(1<<(sum(pal[i>>(2*j)&3]<<(2*j)for j in range(3)))for i in range(64)if f>>i&1)
 core=0
 for i in range(64):
  if q>>i&1:core|=1<<(i&15)
 if core in e:
  cap=tuple(max(cs[m]for cs in C)for m in range(16))
  assert cap[1]==cap[2]==1
  F[q]=cap
print('VV exceptional 4-supported profiles',len(F),Counter(f.bit_count()for f in F))
if len(sys.argv)>2:
 with open(sys.argv[2],'w')as f:
  for x in sorted(F):
   print(f'{x:016x}', ''.join(map(str,F[x])),file=f)
