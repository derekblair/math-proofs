from itertools import combinations
B=[[12],[13,14],[15,16],[17],[18,19],[20,21]]
Q=list(range(6)); A=list(range(6,12))
E={tuple(sorted(e)) for e in [*((i,(i+1)%6) for i in Q),*((i,A[i]) for i in Q),(A[0],A[3]),*((A[i],b) for i in Q for b in B[i]),*zip(B[1],B[2]),*zip(B[4],B[5])]}
def near(a):
 return {x for e in E if a in e for x in e if x!=a}
pm=[i for j in range(0,6,2) for i in B[j]]
roster=list(combinations(pm,3))
ports=set(roster[6]); assert ports=={15,16,18}
c=[0,1,2,3,9,6]
assert all(v in near(u) for u,v in zip(c,c[1:]+c[:1]))
assert all(len(near(u))==3 and not u in ports for u in c)
L1=[next(iter(near(u)-set(c))) for u in c]
assert L1==[5,7,8,4,17,12] and not(ports&set(L1))
assert 4 in near(5)
assert len(near(18))==2 and not(near(18)&set(L1))
assert near(15)&set(L1)==near(16)&set(L1)=={8}
print('Transferred ear seed (2,2,t=3,6) to an exact t=2 clean hexagon.')
