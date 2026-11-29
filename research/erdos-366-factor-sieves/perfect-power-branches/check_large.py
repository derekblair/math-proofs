from pathlib import Path
import re
def row(path):
    return Path(path).read_text().strip().splitlines()
cases={5:1000000000,6:10000000000000,8:1000000000,10:1000000000,12:1000000000}
for k,H in cases.items():
    a=row(f'power-{k}.log')
    assert a==row(f'reference/power-{k}.log')
    assert row(f'independent-{k}.log')==row(f'reference/independent-{k}.log')
    result=re.fullmatch(fr'POWER {k} bases 2 {H} candidates (\d+) sum (\d+) exception_ok (\d+) answers 0',a[0])
    independent=re.fullmatch(fr'POWER {k} 2 {H} candidates (\d+) sum (\d+) prime_entries \d+',row(f'independent-{k}.log')[0])
    assert result and independent and result[1]==independent[1] and result[2]==independent[2]
    assert all(s.startswith('PHI ') for s in a[1:])
assert row('independent-3.log')==row('reference/independent-3.log')
ind_c=re.fullmatch(r'POWER 3 2 10000000000000000 candidates (\d+) sum (\d+) prime_entries \d+',row('independent-3.log')[0])
cu=re.fullmatch(r'ROOTS 2 10000000000000000 total=(\d+) sum=(\d+) wheel=201662151 root_hits=0 batch_hits=0',row('pure48.log')[0])
assert ind_c and cu and ind_c.groups()==cu.groups()
print('Independent weighted prime-power census agrees for cubes and all five added exponent branches.')
