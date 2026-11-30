"""Join the complete task's three mixed-support receipts; use only after rooted replay."""
from pathlib import Path
from ast import literal_eval
import re,sys
from collections import Counter
labels=(5905,6354,28707)
want={5905:(57,5072),6354:(142,24952),28707:(107,10154)}
assert len(sys.argv)==4
grand=0
for mask,path in zip(labels,map(Path,sys.argv[1:])):
    assert (path/'TARGET').read_text().strip()==str(mask)
    take={}
    raw=(path/'INDEPENDENT.log').read_text().splitlines()
    for line in raw[1:-1]:
        m=re.fullmatch(r'(\d+) (\([^)]*\)) (\d+) (\d+) (\{.*\})',line)
        assert m is not None
        k,profile,h,n,r=m.groups();k,h,n=map(int,(k,h,n))
        assert k not in take
        assert literal_eval(r).get(1,0)==n
        take[k]=n
    assert (len(take),sum(take.values()))==want[mask] and set(take)==set(range(len(take)))
    count=sum(take.values())
    audit=(path/'AUDIT.log').read_text().splitlines()
    assert len(audit)==2
    for s in audit:
        assert s.split('cases ')[1].split(' ')[0]==str(count)
        assert literal_eval(s.split('quartets ')[1])[-1]==0
    grand+=count
    print(mask,len(take),count)
assert grand==40178 and sum(x[0]for x in want.values())==306
print('complete mixed support classes: 3 support orbits, 306 skeletons, 40178 free representatives')
