from pathlib import Path
from ast import literal_eval
from run_shards import S, same

base=Path('shards'); out=[]; seen=set(); live=[]; writes=0; max_complete=0; missing=[]
for i in range((len(S)+15)//16):
    name=base/f'{i:03}'; inc=S[i*16:i*16+16]; path=name.with_suffix('.log')
    if not path.exists(): missing+=inc;continue
    got=path.read_text(); ident='\n'.join(inc)+'\n'
    assert name.with_suffix('.in').read_text()==ident and same(ident,got)
    for line in got.splitlines():
        if line.startswith('SURVIVES '):
            live.append(line);continue
        x,ok,n=line.rsplit(' ',2); x=literal_eval(x)
        assert x not in seen;seen.add(x);writes+=int(n)
        out.append(line)
        max_complete=max(max_complete,x[-1])
assert len(seen)+len(missing)==len(S)
print(f'{len(seen)} completed; {len(missing)} missing; {writes} exact states; {len(live)} relaxed covers')
if missing: print('First missing longest route:',min(int(x.split()[3]) for x in missing))
if live:Path('RELAXED-SURVIVORS.log').write_text('\n'.join(live)+'\n')
if not missing:
    Path('COMPLETE.log').write_text('\n'.join(out)+'\n')
