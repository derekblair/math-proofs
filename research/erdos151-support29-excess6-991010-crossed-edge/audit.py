from pathlib import Path
import json,re
words=lambda path:set(Path(path).read_text().strip().split(','))
orig=words('ROSTER112.csv')
grid=set().union(*(words(f'STATUS-GATE{i}.csv') for i in range(4)))
q=json.loads(Path('QPATH.json').read_text())
local=set(q['witnessReject'])|set(q['eliminated'])
old_remaining=orig-grid-local
assert len(orig)==112 and len(grid)==75 and len(local)==28
assert len(old_remaining)==33
passed=set()
for file,want in [('REPLAY.log',{'200020','200230'}),('FIVE.log',words('STATUS-ULTRA-DONE5.csv'))]:
    s=Path(file).read_text()
    assert s.strip().endswith('PASS scoped packet and typed completion replay 9-9-10-10')
    assert want<=old_remaining and not want&passed
    passed|=want
    def rows(mode):
        ans=re.findall(rf'^9-9-10-10 statuses (\d{{6}}) packet mode {mode} raw (\d+) (.+) unique (\d+) sha256 ([a-f0-9]{{64}})$',s,re.M)
        assert len(ans)==len(want) and {x[0] for x in ans}==want
        return ans
    assert rows(0)==rows(1)
    for mode in [0,1]:
        check=re.findall(rf'^9-9-10-10 statuses (\d{{6}}) completion mode {mode} (\{{.*\}})$',s,re.M)
        assert len(check)==len(want) and {x[0] for x in check}==want
        assert all(x['cap']==x['whole']==0 for _,obj in check for x in [json.loads(obj)])
        assert f'Fano flag positive signed typed-completion passes mode {mode}' in s
assert len(passed)==7
print('Prior exclusions 940; seven additional; total 947/973; 26 remain')
print('Remaining:',','.join(sorted(old_remaining-passed)))
