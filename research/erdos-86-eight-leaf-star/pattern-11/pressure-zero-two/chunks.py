from pathlib import Path
import sys
D=Path('chunks');D.mkdir(exist_ok=True)
if sys.argv[1]=='p2':
    specs=[(0,f'p2-{i}-{j}',f'low-{i}-{j}.txt',n,i) for i,j,n in ((0,1,5622),(0,2,42766),(0,3,32612),(1,0,23002))]
else:
    specs=[(0,a[0],a[0]+'.txt',int(a[1]),0) for x in Path('p0-census.txt').read_text().splitlines() if (a:=x.split())]
for _,label,file,n,i in specs:
    raw=[tuple(map(int,x.split())) for x in open(file)]
    R=sorted(set(raw))
    assert len(R)==len(raw)==n
    k=2880
    for start in range(0,n,k):
        B=R[start:start+k];name=f'{label}-{start//k}'
        (D/f'{name}.txt').write_text(''.join(' '.join(map(str,x))+'\n' for x in B))
        print(i,name,len(B))
