"""Build finite mathematical array table from the published species rows."""
from pathlib import Path
from itertools import combinations
def parse():
    rows=[]
    for f,n in (('wanless-max-rows.txt',232),('wanless-nmax-rows.txt',139)):
        x=Path(f).read_text().split()
        assert len(x)==n*27 and all(len(s)==9 and set(s)==set('abcdefghi')for s in x)
        rows.extend(x)
    for i in range(0,len(rows),27):
        s=rows[i:i+27]
        A=[(r,c,*(ord(s[9*j+r][c])-97 for j in range(3)))for r in range(9)for c in range(9)]
        assert all(len({(a[i],a[j])for a in A})==81 for i,j in combinations(range(5),2))
        yield A
if __name__=='__main__':
    z=list(parse())
    with open('catalogue-oa.txt','w')as f:
        print(len(z),file=f)
        for A in z:
            for a in A:print(*a,file=f)
    print('Verified OAs',len(z))
