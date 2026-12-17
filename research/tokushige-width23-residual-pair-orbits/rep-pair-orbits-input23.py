from pathlib import Path
import re
P=Path(".")
done=set()
for p in (P/'fresh23-rosters').glob('*.paths'):
    out=P/'completion23-fresh'/(p.stem+'.log')
    if not out.is_file():continue
    m=re.search(r"^inputs (\d+) combinations \d+ profiles (\d+) triples (\d+) sixes (\d+) unresolved (\d+) digest \d+$",out.read_text(),re.M)
    if not m or int(m[5]):continue
    L=p.read_text().splitlines()
    expect=0
    for s in L:
      with open(s) as f:expect+=int(f.readline().split()[7])
    assert expect==int(m[1]) and int(m[2])==int(m[3])+int(m[4])
    assert not set(L)&done
    done.update(L)
for row in (P/'FRESH23-PLAN-ALL.txt').read_text().splitlines():
    w,j,lo,hi=row.split()
    p=P/f'check23-no11-{w}/{j}-{lo}-{hi}.log'
    with p.open() as f:c=int(f.readline().split()[7])
    if c:print(w,p,int(str(p) in done))
