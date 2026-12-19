from itertools import permutations
from math import factorial, prod
from random import Random

def partitions(p):
    if p == 0:
        yield ()
        return
    for blocks in partitions(p - 1):
        yield blocks + ((p - 1,),)
        for i in range(len(blocks)):
            yield blocks[:i] + (blocks[i] + (p - 1,),) + blocks[i + 1:]

def via_partitions(a, w, modulus=None):
    n, p = len(a), len(w) - 2
    cut = 0
    for u in range(n):
        for v in range(n):
            if u == v:
                continue
            common = [x for x in range(n) if a[u][x] and a[v][x]]
            for split in partitions(p):
                factor = prod(
                    (-1)**(len(b)-1) * factorial(len(b)-1) *
                    sum(prod(w[j+2][x] for j in b) for x in common)
                    for b in split)
                cut += w[0][u] * w[1][v] * factor
                if modulus:
                    cut %= modulus
    return cut

def literal(a, w):
    ans = 0
    for v in permutations(range(len(a)), len(w)):
        if all(a[v[0]][x] and a[v[1]][x] for x in v[2:]):
            ans += prod(t[x] for t,x in zip(w,v))
    return ans

def main():
    g = Random(33819)
    ncases = nonzero = 0
    for p in range(3, 6):
        for q in range(18):
            n = p + 2 + q % 2
            a = [[0]*n for _ in range(n)]
            for u in range(n):
                for v in range(u):
                    a[u][v] = a[v][u] = int(g.randrange(9) < q % 10)
            w = [[g.randrange(-2,4) for _ in range(n)] for _ in range(p+2)]
            if q >= 10:
                w[0] = [1] * n
                w[1] = [1] * n
            if q % 5 == 4:
                w = [[1]*n for _ in w]
            ans = literal(a,w)
            assert via_partitions(a,w) == ans
            for field in [2,3,17]:
                assert via_partitions(a,w,field) == ans % field
            if q%5 == 4:
                assert ans % (2*factorial(p)) == 0
            ncases += 1
            nonzero += ans != 0
    print(f'{ncases} literal signed/list injective K2,p controls; {nonzero} nonzero; all exact, also mod 2,3,17.')
if __name__ == '__main__':
    main()
