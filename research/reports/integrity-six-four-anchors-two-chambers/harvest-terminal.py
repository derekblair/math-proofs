"""Aggregate already reconciled receipts. Pass the first-8 and remaining receipt folders."""
import re
from pathlib import Path
from sys import argv
A,B=map(Path,argv[1:])
print("shape chamber begin end calls profiles anchor-balance opposite-ranked fallback chamber-samples literal-samples inputs-sha256 witnesses-sha256")
for shape,tag in (('9','0123'),('10','0132')):
    for a in range(0,112,4):
        b=a+4
        f=(A if a<8 else B)/f"{shape}-{tag}-{a}-{b}"
        status=f.with_suffix('.status').read_text()
        assert re.findall(r'^exit (\d+) ',status,re.M)==['0'],f
        t,u,v=f.with_suffix('.ok').read_text().splitlines()
        nums=re.findall(r'\d+',t)
        c,k,g,p,h,_a,_b=map(int,nums)
        assert k==g+p+h and c>=k
        assert all(re.fullmatch('[0-9a-f]{64}',x.split()[0]) for x in (u,v))
        print(shape,tag,a,b,*nums,u.split()[0],v.split()[0])
