"""Exact coverage of all H14 admitted old deficit patterns."""
from cases19 import P,J,group,point
import sys
sys.path.insert(0,str(P))
from check_d19_masks import model
from d19_data import OLD_ROWS
import base64,gzip,hashlib,json
from collections import Counter
from itertools import combinations_with_replacement
from fractions import Fraction
D=P/'h19-h14'
def weak_cases():
    data=gzip.decompress(base64.b64decode((D/'projection.json.gz.base64').read_bytes()))
    assert hashlib.sha256(data).hexdigest()==(D/'projection.sha256').read_text().strip()
    rows=json.loads(data)
    W={(r,tuple(L)):(k,v) for r,L,k,v in rows};assert len(W)==len(rows)==1872
    accepted=Counter()
    seen=set()
    mask_ids={tuple(t['S'][:9]):i for i,t in enumerate(J) if tuple(t[k] for k in ('ambient_T','core_T','ambient_link','deg'))==(14,14,14,12)}
    assert len(OLD_ROWS)==len(mask_ids)==12
    residual=set()
    for r,S in sorted(OLD_ROWS.items()):
     for deficits in combinations_with_replacement(range(9),3):
      if len(set(deficits))==1:continue # excluded by the census-free D0 lemma
      L=tuple(deficits.count(u) for u in range(9));item=(r,L);seen.add(item)
      tag,raw=W[item]
      C,B,weights=model(S,L,lambda S,L,u,k,m:point(S,deficits,u,k,m))
      w=list(map(Fraction,raw));assert len(w)==len(B)
      rhs=sum(u*v for u,v in zip(w,B))
      bounds=[sum(w[i]*y for i,y in c.items()) for c in C]
      if tag=='infeas':
        assert rhs<0 and all(c>=0 for c in bounds); accepted['infeasible']+=1
      else:
        assert tag!='weak' and rhs==Fraction(tag)
        assert all(x<=y for x,y in zip(bounds,weights))
        if rhs>3:accepted['pays']+=1
        else:accepted['weak']+=1;residual.add((mask_ids[S],deficits))
    assert seen==W.keys()
    assert accepted=={'pays':1032,'infeasible':259,'weak':581}
    return residual,accepted

def obligations():
    A,count=weak_cases()
    L={r:group(J[r]['S'][:9]) for r in {r for r,d in A}}
    oracle={}
    for r,D in sorted(A):
        orbit={(r,tuple(sorted(p[u] for u in D))) for p in L[r]}
        assert orbit<=A
        oracle[min(orbit)]=orbit
    assert len(oracle)==261 and set().union(*oracle.values())==A
    print(dict(count),len(oracle),'orbits',flush=True)
    out={f'14-{s}-{r}-{"".join(map(str,d))}':(r,d,s) for r,d in sorted(oracle) for s in range(3)}
    assert len(out)==783
    return out

if __name__=='__main__':print(len(obligations()),'OBLIGATIONS')
