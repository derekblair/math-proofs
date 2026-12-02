from concurrent.futures import ThreadPoolExecutor,as_completed
from pathlib import Path
import subprocess,sys
D=Path('shards');D.mkdir(exist_ok=True)
rows=sorted(Path('STRONG.txt').read_text().splitlines(),key=lambda line:(int(line.split()[4]),tuple(map(int,line.split()[:4]))))
assert len(rows)==1469
def work(i):
    p=D/f's{i:03d}'
    P=p.with_suffix('.in'); A=p.with_suffix('.part'); B=p.with_suffix('.log'); E=p.with_suffix('.err')
    chunk=rows[i*20:(i+1)*20]
    P.write_text('\n'.join(chunk)+'\n')
    if B.exists():return i,len(chunk),'existing'
    with P.open() as fi,A.open('w') as fo,E.open('w') as fe:
        subprocess.run([sys.executable,'cover4rings_native.py'],stdin=fi,stdout=fo,stderr=fe,check=True)
    from ast import literal_eval
    got=[r for r in A.read_text().splitlines() if not r.startswith('SURVIVES ')]
    assert [literal_eval(x.rsplit(' ',2)[0]) for x in got]==[tuple(map(int,r.split()[:5])) for r in chunk]
    A.rename(B)
    return i,len(chunk),sum(x.rsplit(' ',2)[1]=='True' for x in got)
with ThreadPoolExecutor(max_workers=int(sys.argv[1])) as ex:
    fut=[ex.submit(work,i) for i in range((len(rows)+19)//20)]
    for f in as_completed(fut):print(*f.result(),flush=True)
