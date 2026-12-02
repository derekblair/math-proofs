from pathlib import Path
n,m,*ls=Path('major4').read_text().splitlines()[0].split()
n=int(n)
lines=Path('major4').read_text().splitlines()[1:]
ban=set()
assert not any(x.startswith('single') for x in Path('mp.log').read_text().splitlines())
for s in Path('mp.log').read_text().splitlines():
 if not s.startswith('triple'):ban.add(s)
edges=[s for s in lines[n:] if s not in ban]
assert len(lines[n:])-len(edges)==len(ban)
Path('major5').write_text(f'{n} {len(edges)}\n'+'\n'.join(lines[:n]+edges)+'\n')
print(len(ban),len(edges))
