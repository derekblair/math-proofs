# Neon re-review brief — k4d9 cell (5,2) delta after REVIEW_52 (read-only)

Rules: READ-ONLY on all repo files. Do NOT run lean/lake. Python only as
`nice -n 19 timeout 600 bash -c 'ulimit -v 1500000; python3 ...'`. Scratch ONLY in
/workspace/research/STRC6/k4d9_lrev_scratch. Do not edit, delete, or launch anything else.

Previous report: /workspace/research/STRC6/k4d9_lrev_scratch/REVIEW_52.md (SOUND, GAP 1–3). Check the fixes and new parts:
1. GAP 1: K4D9W52/Bridge.lean section closed. GAP 2: w52d9/mkband52.py indent(…,1) → B5..B8 bullet layout.
   GAP 3: w52d9/mkB15.py/emitB15.py tag 'E%d_G%d_%s'; src/K4D9U5/V re-emitted (b15_index_0_722.json, b15_index_722_1227.json);
   verify every J/*.lean imports the closing module of its own (E, gi, Q) job and the certificate's F/m/q/cq match the job.
2. Ext5 split (w52d9/mkext5b.py): K4D9W52/Ext5D.lean (emb, okAll, emb_spec, restrict), Ext5C0..7 (chunk tables tab<k>:
   ∀ i < 128, okAll (lo + i) (sig<k> (lo + i))), Ext5.lean (tab_all by range split, tab78/tab9/tab10 as ∃ σ, ext5_label).
3. NIT 3 change: w52d9/gen52e.py now `obtain ⟨…⟩ := id H` without job fields and leaves `exact H.j<k> …`.
4. Band E = 10: w52d9/s52f.py (per job K4 else K5; shape52f_e10.pkl), mkjobs52.py E10 entries, K4D9YE10 (gen52e 10),
   B10.lean (tab10 → both K4 [0,1,2,3] and K5 [0..4] embeddings; each job uses its recorded shape), Cell.lean
   (openCell9_52: E ≤ 3 / 4 / 5..10 split, hD 2 ≤ 10), K4D9F/H5.lean (le42_of_cells5) and AxH5.lean.
5. Hygiene over K4D9W52, K4D9YE10, K4D9U5 (new UWr rows R131..R255, new V modules), K4D9F/H5.lean.
Write /workspace/research/STRC6/k4d9_lrev_scratch/REVIEW_52b.md and print a 10-line summary.
