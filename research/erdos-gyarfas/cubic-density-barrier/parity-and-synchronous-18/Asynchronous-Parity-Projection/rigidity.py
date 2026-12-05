from itertools import combinations
import argparse,subprocess
p=argparse.ArgumentParser();p.add_argument('--geng');a=p.parse_args()
D=open('distance15.g6').read().splitlines()
assert len(D)==2 and len(set(D))==2
if a.geng:
    R=subprocess.run([a.geng,'-q','-f','-d4','-D4','15'],check=True,capture_output=True)
    assert sorted(R.stdout.decode().splitlines())==sorted(D)
def dec(s):
    assert ord(s[0])-63==15
    b=''.join(f'{ord(c)-63:06b}' for c in s[1:])
    return {e for x,e in zip(b,((i,j)for j in range(15)for i in range(j))) if x=='1'}
def ok(F):
    A=[set()for _ in range(15)]
    for i,j in F:A[i].add(j);A[j].add(i)
    return len(F)==30 and all(len(v)==4 for v in A) and all(len(A[i]&A[j])<=1 for i,j in combinations(range(15),2))
for i,s in enumerate(D,1):
    F=dec(s);assert ok(F)
    checked=0
    for a,b,c,d in combinations(range(15),4):
        P=[{(a,b),(c,d)},{(a,c),(b,d)},{(a,d),(b,c)}]
        for p in P:
            if not p<=F:continue
            checked+=1
            assert not all(ok(F-p|q) for q in P)
    assert checked==345 # C(30,2) − 15 C(4,2)
    print('isotype',i,'disjoint edge pairs',checked,'no triple pairing switch')
