"""Verify case coverage and native-terminal pin counts before common exact audits."""
from pathlib import Path
from sys import argv

base, atlas, src, out = map(Path, argv[1:5])
q=int(argv[5])
assert q in (4,5)
F=list(map(int,base.read_text().split()[1:65]))*2
N={4:3056,5:22752}[q]
fixed={}
for l in atlas.read_text().splitlines():
    a=list(map(int,l.split())); i=a[0]
    assert i==len(fixed) and len(a)==2*q+2
    fixed[i]=tuple(zip(a[1:-1:2],a[2:-1:2]))
assert len(fixed)==N
chunks=sorted(src.glob('chunk-*.tsv'),key=lambda p:int(p.stem.split('-')[1]))
seen=set();cases=0;total=0
out.mkdir(exist_ok=True)
combined=out/'residue-0.tsv.part'
with combined.open('w') as dst, (out/'case-ledger.tsv.part').open('w') as ledger:
    for f in chunks:
        i=None;p=0;done=0;pins=0;finished=False
        for line in f.read_text().splitlines():
            tag,*a=line.split()
            assert not finished
            if tag=='case':
                assert i is None
                i=int(a[0]);assert i==cases and i<N
                cases+=1;p=0
            elif tag=='pin':
                assert i is not None and a[0]=='12'
                v=tuple(tuple(map(int,e.split(':'))) for e in a[3:])
                x=tuple(k for k,t in v)
                assert len(v)==len(set(x))==12 and tuple(sorted(x))==x
                assert all(0<=k<128 and t in (-1,1) and F[k] in (0,t) for k,t in v)
                assert tuple((k,t) for k,t in v if F[k]==0)==fixed[i]
                assert v not in seen
                seen.add(v);p+=1;pins+=1;total+=1;dst.write(line+'\n')
            elif tag in ('terminal','static-terminal'):
                assert i is not None and int(a[-1])==p
                if tag=='static-terminal':assert int(a[0])==i
                else:assert len(a)==7 and int(a[-2])>=p
                ledger.write(f'{i}\t{line}\n');i=None;done+=1
            elif tag in ('batch-terminal','static-batch-terminal'):
                assert i is None and int(a[0])==done
                if tag=='static-batch-terminal':assert int(a[1])==pins
                finished=True
            else: raise ValueError(line)
        assert finished
    assert cases==N and total==len(seen)
    dst.write(f'terminal 0 0 0 0 0 {total} {total}\n')
combined.rename(out/'residue-0.tsv')
(out/'case-ledger.tsv.part').rename(out/'case-ledger.tsv')
print(f'quota {q} sealed {cases} distinct signed-zero cases and {total} distinct emitted pins')
