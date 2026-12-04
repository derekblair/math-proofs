from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
from subprocess import run
import re,sys
rows=[l.split('\t') for l in Path('USED-TAILS.tsv').read_text().splitlines()]
def check(row):
    s,m,b=row
    o=run([sys.argv[1],*s.split(',')],check=True,capture_output=True,text=True,timeout=90)
    a,c=re.search(r'passes leaves \d+ mass (\d+) combined bound (\d+)',o.stdout).groups()
    assert (a,c)==(m,b)
    return s,a,c
with ThreadPoolExecutor(max_workers=6) as processes:
    for result in processes.map(check,rows):
        print(*result,flush=True)
print(f'All {len(rows)} selected tail envelopes verified.',flush=True)
