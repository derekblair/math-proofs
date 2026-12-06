import sys; from v_sqf_budget import *
lo, hi = int(sys.argv[1]), int(sys.argv[2])
for t in range(lo, hi+1):
    e = mpf(10)**(-(mpf('0.62')*t + 8)); row = [str(t)]
    for kw in [{}, {'K3': mpf(132)}, {'MINE': True}]:
        b = best(t, e, **kw); row.append(f"{float(b[0]*4**t/54):.5f}" if b and b[0] < 0 else "FAIL")
    print(' '.join(row), flush=True)
