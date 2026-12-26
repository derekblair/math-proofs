from pathlib import Path
from itertools import combinations
s=Path(__file__).with_name('r39-32-e104.g6').read_text().splitlines()[0]
ed=set()
for p,(u,v) in enumerate((u,v) for v in range(32) for u in range(v)):
    if (ord(s[1+p//6])-63)>>(5-p%6)&1:ed.add((u,v))
S=[v for v in range(32) if 312538099>>v&1]
assert len(S)==16
def independent(T):
    return all((u,v) not in ed for u,v in combinations(T,2))
assert any(independent(T) for T in combinations(S,5))
assert not any(independent(T) for T in combinations(S,6))
assert sum((u,v) in ed for u,v in combinations(S,2))==34
print('Catalog row 1 mask 312538099: 16 vertices, 34 edges, exact alpha five.')
