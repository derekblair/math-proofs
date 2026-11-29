# v2_B4 re-check (cleanups F3/F4 from VERIFY_B4.md) — 2026-11-28 04:12 PST
**F3 (EmitC6.lean output dir).** v2 EmitC6 rebuilt under run_low.sh (Lean, lowest priority; 04:08 PST, rc=0) with STRC6_EMIT_DIR=v2_B4/d4/cnf_emit.
- 35/35 emitted CNFs are byte-identical to v2_B4/d4/cnf/ and to partB4_snapshot CNFs (sha256), and all 35 sha256 appear in v2_B4/d4/cert_manifest.json.
- So the F3 change only moved the output location; the certified CNFs are unchanged. The live STRC6/d4/cnf was not written.
**F4 (cegar_d4.decode_graph witness filter).** Re-ran only solve_case_cegar(8,5,4,11) from v2 cegar_d4.py with workdir /tmp/strc6_f4 (main() not run, so live STRC6/d4 untouched).
- Independent check: clique ⊆ edges (11 edges, all 11 in the clique), max degree 4, strong clique (every pair shares a vertex or is joined by an edge), C6-free by exhaustive 6-cycle search.
- Output: d4/f4_recheck_witness.json. The old witness listed 3 non-edges (5,6),(5,7),(6,7) in "clique", the cosmetic bug VERIFY_B4 found; v2 lists only real edges. The witness affects only the non-vacuity sanity check, not the UNSAT certificates.
Verdict: cleanups re-checked, certified artifacts unchanged. No new claim.
