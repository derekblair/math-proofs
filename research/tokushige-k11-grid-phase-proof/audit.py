from math import comb
from pathlib import Path
import sys
last=Path(sys.argv[1]).read_text().splitlines()
assert last==['2,4,4,4,4,4,4,4,4\t9']
lines=Path('EXACT.log').read_text().splitlines()
p=lines[0].split()
m,b=int(p[4]),int(p[7])
assert p[0]=='passes' and int(p[2])==238*215*216//2
rs=[tuple(map(int,l.split())) for l in lines[1:]]
assert [k for k,v in rs]==list(range(4,23))
assert m==1728*5184**2 and b==sum(v for k,v in rs)<m
old=118030176
assert old+9==comb(42,8)
print('atlas',old,'new',9,'total',comb(42,8),'tail slack',m-b)
