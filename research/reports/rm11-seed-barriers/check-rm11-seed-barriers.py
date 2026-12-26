#!/usr/bin/env python3
from collections import defaultdict
from itertools import combinations_with_replacement as combinations

# Kavut-Yucel seed, as reprinted in Hou-Sabo-Slaughter arXiv:2611.00070 sec. 6.
HEX='68B7EF2DA03B0D3EA00DB6A96DD99AEAFDB9C842B6D5DC8C4526CE0DD29020DBB75FE3314568344E73688FF0CB2482E065231869E1AA4583765CC491F8A8DB12'
f=[int(b) for c in HEX for b in format(int(c,16),"04b")]
N=len(f)
assert N==512
W=[sum((1-2*s)*(-1)**((a&x).bit_count()%2) for x,s in enumerate(f)) for a in range(N)]
assert max(map(abs,W))==28
P=[i for i,w in enumerate(W) if abs(w)==28]
assert len(P)==210
peak=set(P)
assert min(sum((x^q) in peak for x in P) for q in range(N))==64
weights=dict([(10, 310318), (11, 403095), (18, 148359), (20, 847128), (23, 140802), (33, 144692), (37, 294622), (41, 3568), (51, 981165), (58, 399578), (76, 139964), (80, 785133), (87, 154658), (88, 104813), (97, 697994), (98, 12906), (99, 719921), (100, 444426), (101, 193475), (103, 991285), (115, 404768), (123, 849788), (129, 273441), (130, 133568), (135, 265281), (144, 263422), (149, 474265), (151, 340562), (167, 114233), (183, 798923), (184, 602999), (186, 690713), (193, 368766), (198, 1178721), (206, 213098), (207, 376276), (215, 656633), (219, 56703), (230, 201804), (245, 602715), (253, 78739), (258, 519913), (262, 2452), (264, 269534), (265, 386208), (273, 302457), (289, 380950), (307, 466556), (311, 925352), (313, 180374), (314, 752883), (324, 217591), (338, 180917), (350, 696311), (351, 557293), (367, 373654), (381, 730985), (382, 108884), (396, 505616), (408, 247155), (409, 465670), (415, 118200), (416, 509685), (438, 347268), (442, 517429), (444, 607872), (450, 387510), (455, 1525843), (458, 492255), (464, 71540), (465, 192302), (468, 390832), (470, 410514), (473, 346999), (474, 573970), (486, 614811), (493, 617536), (499, 143195), (501, 163612), (504, 435108), (511, 377724)])
U=[weights.get(p,0) for p in P]
d=6795656
def r(a,x):return (1-2*int(f[x]))*(-1)**((a&x).bit_count()%2)*(1 if W[a]>0 else -1)
col=[sum(v*r(a,x) for a,v in zip(P,U)) for x in range(N)]
assert min(U)>=0 and sum(U)==5*d and max(col)<=d
T=[x for x in range(N) if col[x]==d]
assert len(T)==86
A=[a for a,v in zip(P,U) if v]
masks={x:sum((r(a,x)<0)<<i for i,a in enumerate(A)) for x in T}
full=(1<<len(A))-1
pair=defaultdict(list)
for u,v in combinations(T,2):
    a,b=masks[u],masks[v]
    # target triple negative counts 2,1,0 according to pair counts 0,1,2.
    pair[a^b,full^(a|b)].append((u,v))
support=set();all5=set()
for u,v,w in combinations(T,3):
    a,b,c=(masks[x] for x in (u,v,w))
    odd=a^b^c; carry=(a&b)|(a&c)|(b&c)
    if odd&carry:continue # triple has count 3 on a required coordinate
    for q in pair.get((odd,carry),[]):
        s=tuple(sorted((u,v,w,*q)))
        if any(s.count(x)>2 for x in s):continue
        support.add(s)
        if all(sum(r(a,x) for x in s)>=1 for a in P):all5.add(s)
assert len(support)==6 and not all5
assert all(min(sum(r(a,x) for x in s) for a in P)==-5 for s in support)
print("512 Walsh coefficients, 512 peak translations, exact dual and six tight multisets certified.")
