from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

P = Path(__file__).resolve().parent
with TemporaryDirectory() as d:
    E = {}
    for name in ('r4-orbit', 'r4-prefix', 'r5-marked-orbit', 'r5-signed-pairs', 'r6-gram', 'r6-compress'):
        exe = E[name] = str(Path(d) / name)
        run(['c++', '-O3', '-std=c++20', str(P / f'rank-six-t12-{name}.cpp'),
             '-o', exe], check=True)
    def call(name, *args, data=None):
        return run([E[name], *map(str, args)], input=data, text=True,
                   stdout=-1, check=True).stdout.splitlines()
    def omega(row):
        return sum((int(x)+8) % 3 != 0 for x in row.split())
    def check(tool, rows, budget, weight, expected, *extra):
        lines = call(tool, budget, weight, *extra, data='\n'.join(rows)+'\n')
        key = 'row' if weight < 0 else 'joined'
        assert lines == [f'root {j} {key} {v}'
                         for j, v in enumerate(expected, 1)] + [
                             f'joined {sum(expected)}/{len(expected)}']
        print(tool, budget, weight, expected)
    R = {w: sorted(call('r4-orbit', w, 4), key=omega) for w in range(3)}
    assert [len(R[w]) for w in range(3)] == [3, 1, 3]
    assert [[omega(r) for r in R[w]] for w in range(3)] == [
        [12, 24, 24], [20], [16, 16, 16]]
    check('r4-prefix', R[0][1:], 0, 102, [0, 0])
    check('r4-prefix', R[0][:1], 4, 106, [0])
    check('r4-prefix', R[0][:1], 8, -1, [0])
    assert call('r4-prefix',12,-2,4,data=R[0][0]+'\n')==[
        '2 2 0 12 46 1024','2 2 2 2 32 147456','4 0 2 2 32 73728',
        'root 1 row 1','joined 1/1']
    check('r4-prefix', R[1], 0, 102, [0])
    check('r4-prefix', R[1], 4, 100, [0])
    check('r4-prefix', R[2], 0, 102, [0, 0, 0])
    check('r4-prefix', R[2], 4, 100, [0, 0, 0])
    check('r4-prefix', R[2], 8, 98, [0, 0, 0], 4)
    R = {w: call('r5-marked-orbit', w, 5) for w in (1, 2)}
    assert [len(R[1]), len(R[2])] == [5, 15]
    check('r5-signed-pairs', R[1], 0, 102, [0]*5)
    check('r5-signed-pairs', R[1], 4, 100, [0]*5)
    check('r5-signed-pairs', R[2], 2, -1, [0]*15)
    Z = call('r5-marked-orbit', 0, 5)
    S = {n: [row for row in Z if omega(row)==n] for n in (12,18,24)}
    assert [len(S[n]) for n in sorted(S)] == [1,1,13]
    check('r5-signed-pairs', S[24], 0, 102, [0]*13)
    for n, budgets in ((12,(4,8)),(18,(2,6))):
        for b in budgets:
            check('r5-signed-pairs', S[n], b, -1, [0])
    Y=list(map(int,S[12][0].split()))
    O={x for x,y in enumerate(Y) if (y+8)%3}
    assert max(O)<32
    frames=[]
    for a in range(1,32):
        for b in range(a+1,32):
            if b>(a^b):
                continue
            H=[0,a,b,a^b]
            for x in range(1,32):
                if x not in H:
                    H.extend(x^t for t in H[:])
            H.extend(t^32 for t in H[:])
            n=sum(any(x in O for x in H[i:i+4]) for i in range(0,64,4))
            frames.append((n,tuple(Y[x] for x in H)))
    _,Y=min(frames)
    check('r4-prefix', [' '.join(map(str,Y))], 12, -1, [0], 4)
    bank = call('r6-compress' , data='\n'.join(call('r6-gram'))+'\n')
    assert len(bank)==5
    A = {21:[],24:[]}
    for row in bank:
        Y=list(map(int,row.split()))
        O={x for x,y in enumerate(Y) if (y+8)%3}
        fam=[]
        for a in range(1,64):
            for b in range(a+1,64):
                if b>(a^b):
                    continue
                H=[0,a,b,a^b]
                for x in range(1,64):
                    if x not in H:
                        H.extend(x^t for t in H[:])
                assert len(set(H))==64
                n=sum(any(x in O for x in H[i:i+4]) for i in range(0,64,4))
                fam.append((n,tuple(Y[x] for x in H)))
        assert len(fam)==651
        _,T=min(fam)
        A[len(O)].append(' '.join(map(str,T)))
    assert [len(A[n]) for n in (21,24)]==[1,4]
    check('r4-prefix', A[24], 0, 102, [0]*4, 0)
    check('r4-prefix', A[21], 3, 102, [0], 1)
