from pathlib import Path
import subprocess,tempfile
root=Path(__file__).resolve().parent
with tempfile.TemporaryDirectory() as td:
    td=Path(td)
    for name in ('radical-weight-census','radical-weight-energy-by-rank','rank-six-m14-transform-census'):
        subprocess.run(['c++','-O3','-std=c++20',str(root/(name+'.cpp')),'-o',str(td/name)],check=True)
    def lastweights(name,*args):
        lines=subprocess.check_output([str(td/name),*map(str,args)],text=True).splitlines()
        return {int(t) for s in lines if not s.startswith(('rank ','energy ','candidate ')) for t in s.split()}
    W={k:lastweights('radical-weight-census',k) for k in (4,6,8,10,12)}
    R={k:lastweights('radical-weight-energy-by-rank',k,8) for k in (10,12)}
    assert min(W[10])==64 and min(R[12])==129 and 102 not in W[12]
    line=subprocess.check_output([str(td/'rank-six-m14-transform-census'),'14','8'],text=True).splitlines()
    assert line[0]=='rank 8 leaves 166102528 shortlist 0'
    B={}
    for s in line:
        if s.startswith('energy '):
            w,p,n=map(int,s.split()[1:])
            assert n>0
            B[w]=min(B.get(w,256),p)
    assert B=={110:52,116:36,119:45,122:30}
assert set.intersection(W[4],set(range(106,143,3)))==set()
assert set.intersection(W[6],set(range(105,139,3)))==set()
assert set.intersection(W[8],set(range(104,135,3)))=={104,116,128}
assert set.intersection(R[10],set(range(103,131,3)))=={130}
# At each (t,z) only a computed weight case may need the additional cap.
candidates=[]
for t in (10,14):
    for z in range(0,t+1,2):
        h=101+3*z//2
        if h not in B: continue
        w=(t-z)//2
        assert B[h]>18+3*w
        candidates.append((t,z,h,B[h]))
assert len(candidates)==6
print('Full-rank weight-14 cap checks:',candidates)
