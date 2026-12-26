"""Compare search semantics, not nominal work omitted by pruning."""
from pathlib import Path
from sys import argv
def read(path):
    pins=[]
    terminal=None
    for line in Path(path).open('rb'):
        if line.startswith(b'pin '):
            assert terminal is None
            pins.append(line)
        elif line.startswith(b'terminal '):
            assert terminal is None
            terminal=tuple(map(int,line.split()[1:]))
        else:
            raise ValueError('unexpected output')
    assert terminal is not None and len(terminal)==7 and terminal[-1]==len(pins)
    return pins,terminal
a,A=read(argv[1]);b,B=read(argv[2])
assert a==b
assert A[0]==B[0] and A[3:]==B[3:] and B[1]<=A[1] and B[2]<=A[2]
print('equal ordered pins',len(a),'semantic terminal',A[3:])
print('nominal right leaves / pairs',A[1:3],'->',B[1:3])
