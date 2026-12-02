from math import comb
from forms import C,sig
from pathlib import Path
import re
scan=[list(map(int,s.split())) for s in Path('scan.out').read_text().splitlines()]
verify=[list(map(int,re.findall(r'\d+',s))) for s in Path('fallback.out').read_text().splitlines()]
assert len(scan)==len(C)==len(verify)==15
for i,(f,k,c,m) in enumerate(scan):
 assert f==i and k==len(sig(C[i]))
 assert c==sum(comb(k,j) for j in range(11,k+1))
 assert m==len(Path(f'res{i}.txt').read_text().splitlines())
 a,c2,w1,w2,g,_=verify[i]
 assert i==a and c2==m and w1+w2==m and g==0
 assert not Path(f'bad{i}.txt').read_text().strip()
print('forms',len(C),'all masks',sum(row[2] for row in scan),'fallback',sum(r[1] for r in verify),
      'anchor–outside',sum(r[2] for r in verify),'outside–outside',sum(r[3] for r in verify))
