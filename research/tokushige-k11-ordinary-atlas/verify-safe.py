from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
from subprocess import run
import re,sys
exe=sys.argv[1]
records=[l.split('\t') for l in Path('SAFE-NEW.tsv').read_text().splitlines()]
def check(r):
    shape,a,b,raw=r
    t=run([exe,*shape.split(',')],capture_output=True,text=True,check=True,timeout=110).stdout
    z=re.search(r'passes leaves (\d+) mass (\d+) combined bound (\d+)',t)
    assert z and z[2]==a and z[3]==b
    return shape,a,b,raw
with ThreadPoolExecutor(max_workers=6) as p:
    for r in p.map(check,records):print(*r,sep='\t',flush=True)
print('Exact reference cold replay:',len(records),'safe shapes')
