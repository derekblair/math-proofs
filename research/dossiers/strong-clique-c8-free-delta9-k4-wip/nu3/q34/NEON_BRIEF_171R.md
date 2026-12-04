# Neon review 171R (read-only)

Rules: read-only. Python only as `nice -n 19 timeout 600 bash -c 'ulimit -v 1500000; python3 ...'`; scratch in
/workspace/research/STRC6/k4d9_lrev_scratch/. No lean/lake. Write the verdict to
/workspace/research/STRC6/k4d9_lrev_scratch/REVIEW_171.md (SOUND / GAP / NIT per item, with file:line).

Review:
1. lean_probe/src/K4D9R/TwoK4.lean (built rc=0): `sc_pick`, `two_k4`, `not_hyp_twoK4`. Check the math, that it uses only
   SC/free/einj/cQ of `K4D9U3.Hyp` (K4D9U3/World.lean), hygiene (no sorry/admit/native_decide; `decide` only on concrete data),
   and the `neq` macro.
2. lean_probe/src/K4D9U3/V/F55_13_13/G2_688/Final.lean (rc=0; same file in nu3/q34/r6t/...): the statement must match vector 171 of
   nu3/q34/vectors_55.json exactly (q, cq, F, m) and match how nu3/q34/emitdone.py:73 uses `<ns>.not_hyp` for r6 keys.
3. Wiring: nu3/q34/t6_r6index_171.json, t6_r6mods_171.txt, q55e.sh (copies them to b13_55_r6*), and emitdone.py lines 44-60
   (R6PRE copy; with the index file present, emit6_3 is not re-run). Will the 55 Done module import and use the Final correctly?
   Is the order (TwoK4 before Final) right in the build list?
4. Is there anything in the (3,4) closing chain (K4D9F/C34fin.lean and the 55 Done/Fam modules) that still expects a recL7
   `closed7` for 171?
