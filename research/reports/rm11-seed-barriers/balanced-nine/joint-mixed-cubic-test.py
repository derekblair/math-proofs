"""An exact relaxation: Parseval, cross Parseval, cubic congruence."""
from collections import Counter
from pathlib import Path
M = 768
MASK = (1 << M) - 1

def check(a, k, limit=100000):
    opts = []
    for x in a:
        ts = [t for t in range(-k, k+1, 2)
              if (x+t-2)%4 == 0 and abs(x-3*t) in (2, 6, 10, 18)]
        if not ts:
            return "reject"
        opts.append(sorted({(t*t, x*t, x*(t**3-(3*k-2)*t)%M) for t in ts}))
    opts.sort(key=len)
    energy = 128*k
    cross = tuple(128*(k-q) for q in range(min(k,12-k)+1))
    lo_e, hi_e, lo_c, hi_c = ([0]*(len(a)+1) for _ in range(4))
    for i in range(len(a)-1, -1, -1):
        es, cs, _ = zip(*opts[i])
        lo_e[i] = lo_e[i+1]+min(es); hi_e[i] = hi_e[i+1]+max(es)
        lo_c[i] = lo_c[i+1]+min(cs); hi_c[i] = hi_c[i+1]+max(cs)
    states = {(0,0): 1}
    for i,o in enumerate(opts,1):
        nxt = {}
        emin,emax = energy-hi_e[i],energy-lo_e[i]
        for (e,c), bits in states.items():
            for de,dc,m in o:
                ee,cc = e+de,c+dc
                if not emin <= ee <= emax:
                    continue
                if not any(cc+lo_c[i] <= g <= cc+hi_c[i] for g in cross):
                    continue
                key = (ee,cc)
                nxt[key] = nxt.get(key,0) | (((bits << m) | (bits >> (M-m))) & MASK)
        if not nxt:
            return "reject"
        if len(nxt) > limit:
            return "capacity cutoff"
        states = nxt
    return "pass" if any(states.get((energy,c),0)&1 for c in cross) else "reject"

if __name__ == "__main__":
    stats = Counter()
    for l in Path("k10-12/local.jobs").read_text().splitlines():
        j,k,w = map(int,l.split())
        if j not in (82,83,84,85,86,87,88,89,90):
            continue
        a = list(map(int,Path(f"k10-12/rep-11-7-{j}.base").read_text().split()[129:257]))
        assert len(a)==128
        status = check(a,k)
        print(j,k,status,flush=True)
        stats[status]+=1
    print(sorted(stats.items()))
