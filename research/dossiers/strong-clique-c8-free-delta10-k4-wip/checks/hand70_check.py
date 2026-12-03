# Checks the finite side-conditions of PROOF §M (native, Neon review pending): the 13 (7,0) residues match the 5 class
# templates exactly (G[U] edge sets, vectors), caps and at-cap sets are as claimed, and every SL / pigeonhole bound
# used in §M holds. (The graph-theoretic steps are the hand arguments; this script only checks the arithmetic and data.)
import json, itertools
B=json.load(open('../search/bad13.json')); D=10
K7=set(itertools.combinations(range(7),2))
T={1:({(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(5,6)},[0]),
   2:({(0,1),(0,2),(0,5),(0,6),(2,5),(2,6),(3,4),(5,6)},[1]),
   3:({(0,3),(1,2),(1,4),(1,5),(2,4),(2,5),(4,5)},list(range(2,9))),
   4:({(0,1),(0,2),(0,6),(1,2),(1,6),(2,6)},[9,10,11]),
   5:({(1,2),(1,3),(2,3),(4,5),(4,6)},[12])}
ok=True
def chk(c,msg):
    global ok
    if not c: ok=False; print('FAIL',msg)
for cl,(E,idx) in T.items():
    for i in idx:
        F,m=B[i]; GU=K7-set(map(tuple,F)); chk(GU==E,f'class {cl} vec {i} G[U]')
        deg=[sum(1 for e in GU if x in e) for x in range(7)]; cap=[D-d for d in deg]
        chk(sum(m)==29+len(F),f'{i} need'); chk(all(m[x]<=cap[x] for x in range(7)),f'{i} caps')
        atcap={x for x in range(7) if m[x]==cap[x]}
        if cl==4:
            K=[0,1,2,6]; v=[x for x in (3,4,5) if m[x]==10]; chk(len(v)==1 and all(m[k]==7==cap[k] for k in K),f'{i} c4')
            v=v[0]; chk(deg[v]==0,'iso'); R=[m[k]-2 for k in K]; chk(min(R)>=3 and sum(R)>10,f'{i} K4P')
        if cl==3:
            K=[1,2,4,5]; chk(all(cap[k]==7 for k in K) and deg[6]==0,f'{i} c3 caps')
            if m[6]==10: R=[m[k]-2 for k in K]; chk(10-7>=3 and min(R)>=3 and sum(R)>10,f'{i} c3 n6=10')
            else: chk(m[6]==9 and all(m[k]==7 for k in K) and min(5,7)*4>10,f'{i} c3 n6=9')
        if cl==2:
            chk(atcap>={0,1,2,5,6} and cap[1]==9 and deg[1]==1 and (0,1) in GU,f'{i} c2')
            chk(5+5>9 and 5-1>=1 and 5-2>=1,'c2 pigeon')
        if cl==5:
            chk(atcap>={0,4,5,6} and deg[0]==0 and cap[0]==10 and cap[4]==8 and cap[5]==cap[6]==9,f'{i} c5')
            s4=min(8,8-2); s5=min(8,9-2); chk(s4==6 and s5==7 and s4+s5-10>=3 and s5-2>=1 and s5-3>=1,'c5 nums')
        if cl==1:
            chk(atcap>={0,1,2,3,4} and cap[2]==cap[3]==cap[4]==8 and m[5]>=3 and m[6]>=3 and (5,6) in GU,f'{i} c1')
            chk(all((a,b) in GU for a in (0,1) for b in (2,3,4)) and (0,1) in GU,'c1 join')
            chk(8-2==6 and 8-1==7>=3 and 6-2>=1,'c1 nums')
print('ALL OK' if ok else 'FAILURES')
