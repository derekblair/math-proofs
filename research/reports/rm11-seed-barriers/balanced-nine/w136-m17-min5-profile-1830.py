from math import comb

N = 17
S = (5, 6, 7, 8)


def krawtchouk(j, a):
    return sum((-1)**i * comb(a, i)*comb(N-a, j-i)
               for i in range(max(0, j-(N-a)), min(j, a)+1))


def profiles():
    # (17-2s)^2 = 49,25,9,1. Subtract the 255-unit baseline.
    budget = 256*N - N*N - 255
    for a in range(min(255, budget//48)+1):
        for b in range(min(255-a, (budget-48*a)//24)+1):
            c, remainder = divmod(budget-48*a-24*b, 8)
            d = 255-a-b-c
            if remainder or d < 0:
                continue
            counts = (a,b,c,d)
            for j in range(N+1):
                q = krawtchouk(j,0) + krawtchouk(j,N)
                q += sum(count * (krawtchouk(j,s)+krawtchouk(j,N-s))
                         for s,count in zip(S,counts))
                if q < 0 or q % 512:
                    break
            else:
                yield counts


assert list(profiles()) == [(34,68,68,85)]
print("unique short-cut profile", list(zip(S,next(profiles()))))
