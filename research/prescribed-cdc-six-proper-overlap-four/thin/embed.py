"""Embed the conditioned four-shared profile and cuts in five labels."""
import sys
from pathlib import Path
for line in Path(sys.argv[1]).read_text().splitlines():
 row=[int(x,16) for x in line.split()]
 assert len(row)==9 and all(0<=a<18 for a in row[1:])
 f=row[0];b=[0]*4
 for x in range(64):
  if f>>x&1:
   p,v=x>>3,x&7
   p|=(p.bit_count()&1)<<3
   v|=(1^(v.bit_count()&1))<<3
   j=16*p+v;b[j//64]|=1<<(j%64)
 clip=sum(x<<(5*i) for i,x in enumerate(row[1:]))
 print(*[f'{n:x}' for n in b],f'{clip:x}')
