#!/usr/bin/env python3
"""Exact statistics of emitted reachable states; completeness depends on generator status."""
import collections,sys
stat=collections.defaultdict(collections.Counter)
for row in open(sys.argv[1]):
 s,n,o,*ws=row.split(); s,n,o=map(int,(s,n,o))
 if s!=31:continue
 flags=0;N=0
 for j,w in enumerate(ws):
  z=int(w,16)
  while z:
   i=(z&-z).bit_length()-1;z&=z-1;N+=1
   p,v=divmod(j*64+i,16)
   p|=(p.bit_count()%2)<<4
   v|=(1-v.bit_count()%2)<<4
   flags|=31^(p|v)
 assert n==N
 stat[flags.bit_count()][n]+=1
for d,c in sorted(stat.items()):
 print(d, 'dirty:',sum(c.values()), 'full orbits, minimum',min(c),'multiplicity',c[min(c)])
