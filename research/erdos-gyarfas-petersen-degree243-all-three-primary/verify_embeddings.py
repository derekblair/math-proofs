from pathlib import Path
import gzip,json
from chart_forms import R,cover,literal_lift
ROOT=Path(__file__).resolve().parent
S=json.loads((ROOT/'holdouts.json').read_text())
assert set(S)=={'3','4'} and set(S['3'])=={'1633689'} and set(S['4'])=={'14881077'}
parts=json.loads((ROOT/'cores-index.json').read_text())
assert parts==[f'cores-{i:02d}.part'for i in range(len(parts))]
D=json.loads(gzip.decompress(b''.join((ROOT/name).read_bytes() for name in parts)))
for i,H in S.items():
    T=D['base'][i]['base']
    E=[];nn=6
    for a,b,w in T:
        x=a
        for j in range(w-1):
            E.append((x,nn));x=nn;nn+=1
        E.append((x,b))
    for v,p in H.items():
        G=literal_lift(cover(R[int(i)]),tuple(int(v)//3**j%3 for j in range(16)))
        assert len(p)==len(set(p))==nn
        assert all((p[a],p[b])in G for a,b in E)
print('verified both exceptional compact core embeddings')
