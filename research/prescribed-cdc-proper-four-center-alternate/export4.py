from proper4_terminal import *
small=frontier()
d=read_old('four_mark_16digits.txt','envelope')
out=open('ordinary_small4.txt','w')
for n in range(1,4):
 for r in small[(1<<n)-1]:
  C=[cutLookup(r,w,tuple(range(n)))[0]for w in range(1<<n)]
  print(n,hex(sum(1<<(i&((1<<(2*(n-1)))-1))for i in r[1]))[2:],''.join(map(str,C)),file=out)
for f,c in list(d.items())+[(frozenset(oldWord(x)for x in range(64)),(0,)+(4,)*14+(1,))]:
 print(4,hex(sum(1<<(i&63)for i in f))[2:],''.join(map(str,c)),file=out)
