from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
from subprocess import run
import sys
import re
cases=[]
for line in Path('conditional-shapes.tsv').read_text().splitlines():
    ok,m,b,k,*q=line.split()
    if ok=='1': cases.append((q,m,b))
assert len(cases)==491
cases.sort(key=lambda r:(len(r[0]),int(r[1]),r[0]))
def check(a):
    q,m,b=a
    t=run([sys.argv[1],*q],capture_output=True,text=True,check=True).stdout
    z=re.search(r'passes leaves (\d+) mass (\d+) combined bound (\d+)',t)
    assert z and z[2]==m and z[3]==b,(q,m,b,t)
    return ','.join(q),m,b
with ThreadPoolExecutor(max_workers=8) as p:
    for row in p.map(check,cases): print(*row,sep='\t',flush=True)
