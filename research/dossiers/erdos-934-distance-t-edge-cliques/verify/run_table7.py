import sys; from v_sqf_budget import *
ts = [int(x) for x in sys.argv[1:]]
for t in ts:
    l = thresh(t); c = int(floor(l)) - 1; e = mpf(10)**c
    out = [f"t={t} eps0=10^{float(l):.3f} quote 1e{c}"]
    for name, kw in [('K44', {}), ('K132', {'K3': mpf(132)}), ('K20.02', {'K3': mpf('20.02')}), ('K5x3', {'K5': mpf(3000)}),
                     ('MINE', {'MINE': True}), ('K132+K5x3', {'K3': mpf(132), 'K5': mpf(3000)})]:
        b = best(t, e, **kw); out.append(f"{name}:{float(b[0]):.5g}(n{float(b[0]*4**t/54):.4f})" if b else f"{name}:FAIL")
    print(' | '.join(out), flush=True)
