import sys; from v_sqf_budget import *
# corrected T_GEN (1.2): |g-x| <= c_Delta + 3rho(v) + 4rho(w)  =>  7 rho_S in ErrG
mode = sys.argv[1]
if mode == 'table':
    for t, c in [(4,-11),(5,-12),(6,-13),(7,-13),(8,-14),(9,-14),(10,-15),(11,-16),(12,-16),(16,-19),(20,-21),(30,-27),(50,-40),(100,-70)]:
        e = mpf(10)**c; r = [f"t={t} 1e{c}"]
        for nm, kw in [('K44,7rho', {'RHOE': 7}), ('K132,7rho', {'RHOE': 7, 'K3': mpf(132)}), ('K132+K5x3,7rho', {'RHOE': 7, 'K3': mpf(132), 'K5': mpf(3000)})]:
            b = best(t, e, **kw); r.append(f"{nm}:{float(b[0]*4**t/54):.4f}" if b and b[0] < 0 else f"{nm}:FAIL")
        print(' | '.join(r), flush=True)
else:
    lo, hi = int(sys.argv[2]), int(sys.argv[3])
    for t in range(lo, hi+1):
        e = mpf(10)**(-(mpf('0.62')*t + 8)); row = [str(t)]
        for kw in [{'RHOE': 7}, {'RHOE': 7, 'K3': mpf(132)}]:
            b = best(t, e, **kw); row.append(f"{float(b[0]*4**t/54):.5f}" if b and b[0] < 0 else "FAIL")
        print(' '.join(row), flush=True)
