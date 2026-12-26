# Round 29: per-root kills from agy's Theorems 1 and 2 (ANSWER_29), both verified by me line by line (LOG 29.2).
# Theorem 1: e = 0, cp3 = 0, every N4 type has w <= 4, and some (2,4,4) vertex. Then n_{w=4} >= 17 - cp2, and
#   if cp2 = 0, sum_x (6 - m)(w - k) >= 20.
# Theorem 2: cp2 = cp3 = e = 0, N4 types only (2,2,2), (3,3,3), (3,4,4), (4,4,4). Then n_(3,4,4) is not in {1,2,3,4}.
def types_all(p):
    out=[((1,1,1,0),p['n111']),((2,2,2,0),p['n222']),((3,3,3,0),p['n333'])]+list(p['types'])
    return [(t,c) for t,c in out if c]
def thm1(p):
    if p['e'] or p['cp3']: return False
    T=types_all(p)
    if any(t[2]>4 for t,c in T): return False
    if not any(t[:3]==(2,4,4) for t,c in T): return False
    nw4=sum(c for t,c in T if t[2]==4)
    if nw4<17-p['cp2']: return True
    if p['cp2']==0 and sum(c*(6-t[1])*(t[2]-t[0]) for t,c in T)<20: return True
    return False
def thm2(p):
    if p['e'] or p['cp2'] or p['cp3']: return False
    T=types_all(p)
    if any(t[:3] not in [(2,2,2),(3,3,3),(3,4,4),(4,4,4)] for t,c in T): return False
    n344=sum(c for t,c in T if t[:3]==(3,4,4))
    return 1<=n344<=4
