import re
from pathlib import Path
def read(name):
    return Path(name).read_text()
def raw(line):
    return int(re.search(r'\braw (\d+)', line).group(1))
def main():
    shared = set()
    for name in ('THIN-FORWARD.cpp', 'THIN-FAST.cpp', 'THIN-FASTER.cpp'):
        source = read(name)
        shared.add(source[source.index(' vector<int> fix;'):source.index(' order.resize(T.size());')])
    assert len(shared) == 1
    p, m, t = [read(n).splitlines() for n in ('PREFIX.log', 'MIDDLE.log', 'TAIL.log')]
    for a in (p,m,t):
        assert 'setup 298615 53654 nodes 31225' in a
        assert all(line.endswith('hit 0') for line in a if line.startswith(('i ', 'DONE ')))
    assert 'outer shard 15500 50000' in m and 'outer shard 50000 53654' in t
    pb = next(line for line in p if line.startswith('i 15500 '))
    mb = next(line for line in m if line.startswith('i 15500 '))
    assert m[-1].startswith('DONE ') and t[-1].startswith('DONE ')
    # PREFIX includes the first middle row; subtract it exactly once.
    seg = raw(pb)-raw(mb), raw(m[-1]), raw(t[-1])
    assert seg == (634758048,6222531970,1054817249), seg
    print('identical literal table and orbit order for all implementations')
    print('complete disjoint range counts:', *seg)
    print('total normalized first / relative-second pairs:',sum(seg))
    print('accepted third profiles: 0')
if __name__ == '__main__':
    main()
