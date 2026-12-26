"""Filter a sealed residue by all 128 affine layer shears directly."""
from pathlib import Path
from sys import argv
mask=[sum(1<<x for x in range(64) if ((x|64)&a).bit_count()%2) for a in range(128)]
n=kept=0
for row in Path(argv[1]).read_text().splitlines():
    tag,*rest=row.split()
    if tag!='pin':
        assert tag=='terminal'
        continue
    n+=1
    p=[int(z.split(':')[0]) for z in rest[3:]]
    low=sum(1<<x for x in p if x<64)
    high=sum(1<<(x-64) for x in p if x>=64)
    diff=low^high
    if all(not ((low^d)&(d&-d)) for a in mask if (d:=diff&a)):
        print(row)
        kept+=1
print(n,kept,file=__import__('sys').stderr)
