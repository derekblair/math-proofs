from subprocess import run
from pathlib import Path
import re
controls=[(1,1000000), (10**24+1,10**24+10**17),(10**26+10**19,10**26+2*10**19),(10**27+10**20,10**27+2*10**20)]
def r(mode,a,b):
    p=run(["./batch",mode,str(a),str(b),"14","forward"],text=True,capture_output=True,check=True)
    l=p.stdout.strip().splitlines()
    k={m[1]:int(m[2]) for m in re.finditer(r"(\w+)=(\d+)",l[-1])}
    return l[:-1],k
for a,b in controls:
    x,y=r("batch",a,b),r("trial",a,b)
    assert x[0]==y[0]==[]
    for k in ("L","X","P","cube_full","ignored_cubes","candidates_after_wheel","other_hits","forward_root_hits"):
        assert x[1][k]==y[1][k]
print("Matched per-candidate trial and batch decisions, small and high-band controls.")
