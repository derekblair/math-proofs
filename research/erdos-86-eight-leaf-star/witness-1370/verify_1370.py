"""An exact 1370-edge witness in the prescribed eight-leaf-star class of Q9."""
from itertools import combinations

translation = 15
# Increasing numerical representatives, partitioned by parity. A zero means
# that the central edge is positive; all other spins mark a negative central edge.
left = "---------+0+-+---+++---+-+--0+-+++-+--0-0-++++++-0++----+++-++--"
right = "+---0-+--+-------+--+--+-0-+-+-----0------+-++-+--++--++++---+-0"
assert len(left) == len(right) == 64
rep = [min(x,x^translation) for x in range(256)]
shores = [[x for x in range(256) if x==rep[x] and x.bit_count()%2==p] for p in range(2)]
vals = {x:"-0+".index(s)-1 for side, ss in zip(shores,(left,right)) for x,s in zip(side,ss)}
def sign_power(k):
    return (-1)**(k%2)
def phase(x):
    r=rep[x]
    return 1 if x==r else sign_power(sum(((translation&((1<<j)-1)).bit_count()) for j in range(8) if r&(1<<j)))
holes = {x for x in range(256) if vals[rep[x]]==0}
f = [phase(x)*(vals[rep[x]] or 1) for x in range(256)]
def sign(x,j):
    y=x&255
    if j==8:
        return 1 if y in holes else -1
    z=y^(1<<j)
    low=sign_power((y&((1<<j)-1)).bit_count())*f[y]*f[z]
    return low if not x>>8 else low*(1 if (y in holes)==(z in holes) else -1)
sig = [[sign(x,j) for j in range(9)] for x in range(512)]
assert all(sig[x][j]==sig[x^(1<<j)][j] for x in range(512) for j in range(9))
faces=0
for j,k in combinations(range(9),2):
    for x in range(512):
        if x&((1<<j)|(1<<k)):
            continue
        a,b,c,d=sig[x][j],sig[x][k],sig[x^(1<<j)][k],sig[x^(1<<k)][j]
        assert min(a,b,c,d)==-1 and a*b*c*d==(1 if k==8 else -1)
        faces+=1
count=sum(sig[x][j]==1 for x in range(512) for j in range(9) if not x&(1<<j))
periods=[a for a in range(256) if all(sig[x]==sig[x^a] for x in range(512))]
assert (count,faces,periods)==(1370,4608,[0,15]), (count,faces,periods)
print(f"positive={count}; all {faces} squares checked; central holes={len(holes)}; exact leaf periods={periods}")

# Compare the two portable representations as an optional round-trip check.
if __name__ == "__main__":
    import sys
    if len(sys.argv)==2:
        import re
        from pathlib import Path
        data=Path(sys.argv[1]).read_text()
        rows=data.split("def rows (i : Nat) : Nat := match i with\n",1)[1].split("def stripes",1)[0]
        assert {int(i):int(x) for i,x in re.findall(r"\| (\d+) => (\d+)",rows)} == {
            j:sum(1<<x for x in range(512) if sig[x][j]==1) for j in range(9)
        }
        print("all nine explicit Lean rows match the spin lift")
