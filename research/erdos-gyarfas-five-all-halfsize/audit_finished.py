from pathlib import Path
from ast import literal_eval
from run_shards import S,same

W=Path('shards')
complete_lengths={}
all_lengths={}
out=[]; statuses=set(); samples=[]
for row in S:
    L=int(row.split()[3]);all_lengths[L]=all_lengths.get(L,0)+1
for i in range((len(S)+15)//16):
    name=W/f'{i:03}'
    p=name.with_suffix('.log');q=name.with_suffix('.in')
    if not p.is_file():continue
    text=p.read_text()
    assert same(q.read_text(),text)
    for row in text.splitlines():
        if row.startswith('SURVIVES '):continue
        S0,ans,N=row.rsplit(' ',2);S0=literal_eval(S0)
        assert S0 not in statuses;statuses.add(S0)
        complete_lengths[S0[-1]]=complete_lengths.get(S0[-1],0)+1
        if ans=='True':samples.append(S0)
        out.append(N)
frontier=max(all_lengths)
for L in sorted(all_lengths):
    if complete_lengths.get(L,0)<all_lengths[L]:
        frontier=L-1;break
print(len(out),'fully sealed; exact states',sum(map(int,out)),'all L≤',frontier,'covered; reduced-cover survivors',samples)
