# gate 0C probe (native, Neon review pending; synthetic, not part of any proof)
K4D9P = Δ=9 port of the K4D10G (4,3) certificate checker (Check/CtxT/Cert): only the three Δ constants changed (capU 10→9,
free 10→9, cond 10→9); gen/ = ported gen43cert (ctx.py, gencert.py, emit.py). Built with k4d10/lean/c.sh (memacct gate,
run_low_lean_candidate_v3.sh flock, 1000 MiB VmHWM cap), oleans in /tmp/K4D9P/olean. Only selected generated modules are kept
in src/K4D9P/H1 (full emit in /tmp/k4d9probe_emit, scratch).
H1 = heaviest Δ=9 (4,3) vector from exp01 (C7_16_813, F atlas 17, m = (5,8,5,8); 10,142 leaves with early-R2+R6 in Python).
With the unchanged K4D10 rule set (no early-R2, no R6) it needs 627,264 leaves (64 .full) = 8,688 part modules, and the single
combine module Main.lean is 2.1 MB with 8,688 imports (not built). Built modules: see probe_H1.log.
