from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

P = Path(__file__).resolve().parent
with TemporaryDirectory() as d:
    E = {}
    for name in ('r4-orbit', 'r4-prefix', 'r5-marked-orbit', 'r5-signed-pairs'):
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
    check('r4-prefix', R[1], 0, 102, [0])
    check('r4-prefix', R[1], 4, 100, [0])
    check('r4-prefix', R[2], 0, 102, [0, 0, 0])
    check('r4-prefix', R[2], 4, 100, [0, 0, 0])
    check('r4-prefix', R[2], 8, 98, [0, 0, 0], 4)
    R = {w: call('r5-marked-orbit', w, 5) for w in (1, 2)}
    assert [len(R[1]), len(R[2])] == [5, 15]
    check('r5-signed-pairs', R[1], 0, 102, [0]*5)
    check('r5-signed-pairs', R[1], 4, -1, [1, 1, 1, 1, 0])
    check('r5-signed-pairs', R[2], 2, -1, [0]*15)
