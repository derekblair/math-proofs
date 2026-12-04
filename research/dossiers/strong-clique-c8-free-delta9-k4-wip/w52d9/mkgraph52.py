# mkgraph52.py: K4D9Y/Graph.lean (cell (5,2) band E = 4) from K4D9S/Graph.lean (lemmas, Fin 6 -> Fin 5) and K4D9W52/Le3.lean
# (5-vertex cell body) (native, Neon review pending).
import re, sys
S = '/workspace/research/STRC6/k4d9/lean_probe/src/'
top = sys.argv[1]
s = open(S + 'K4D9S/Graph.lean').read()
i = s.index('section\nvariable'); j = s.index('/-- **Cell (6,1)')
lem = s[i:j]
for a, b in [('Fin 6', 'Fin 5'), ('K4D9X.bInd', 'K4D9V.bInd'), ('K4D9X.degU', 'K4D9V.degU'), ('Fin.sum_univ_six', 'Fin.sum_univ_five'),
             (' +\n      K4D9V.bInd G u v 4 + K4D9V.bInd G u v 5) := by', ' +\n      K4D9V.bInd G u v 4) := by'),
             ('(G.neighborFinset (u v) \\ U).card ≤ 3 + (', '(G.neighborFinset (u v) \\ U).card ≤ 4 + ('),
             ('/-- `|N(u v) \\ U| ≤ 3 + Σ_j b v j`. -/', '/-- `|N(u v) \\ U| ≤ 4 + Σ_j b v j`. -/'),
             ('k4pN G', 'K4D9S.k4pN G'), ('k3pN G', 'K4D9S.k3pN G')]:
    assert a in lem, a
    lem = lem.replace(a, b)
assert 'K4D9X' not in lem and 'Fin 6' not in lem
le3 = open(S + 'K4D9W52/Le3.lean').read()
k = le3.index('/-- **Cell (5,2)'); body = le3[k:le3.index('end K4D9W52')]
for a, b in [('/-- **Cell (5,2) at Δ = 9, band E ≤ 3** (the (5,1) tree `K4D9V.w5_`, Σ n ≥ 30 + |F|). -/',
              '/-- **Cell (5,2) at Δ = 9, band E ≤ 4** (tree `K4D9Y.w5_`: W50Closes + K4PCap, Σ n ≥ 29 + |F|). -/'),
             ('theorem cell52_le3', 'theorem cell52_le4'),
             ('(hE : (C.filter fun e => ∀ v ∈ e, v ∉ U).card ≤ 3)', '(hE : (C.filter fun e => ∀ v ∈ e, v ∉ U).card ≤ 4)'),
             ('  have hD3 : (3 : ℕ) ≤ 3 := le_rfl\n', '  have hD3 : (4 : ℕ) ≤ 4 := le_rfl\n'),
             ('refine K4D9V.w5_ (n := fun i => (extNbrs C U (u i)).card) ⟨K4D9V.w50Closes_of_graph G hC8 C hC U u hu_mem hu_inj,\n    hb, hs, ',
              'refine w5_ (n := fun i => (extNbrs C U (u i)).card) ⟨K4D9V.w50Closes_of_graph G hC8 C hC U u hu_mem hu_inj,\n    k4c_of G hC8 C hC hdeg U u hu_mem hu_inj hUimg, k3c_of G hC8 C hC hdeg U u hu_mem hu_inj hUimg,\n    hb, hs, hd, ')]:
    assert a in body, a
    body = body.replace(a, b)
hdr = s[:i]
hdr = re.sub(r'public import K4D9S\.T\d+', 'public import K4D9Y.%s' % top, hdr).replace('public import K4D9X.Graph', 'public import K4D9V.Graph')
hdr = re.sub(r'/-!.*?-/', '''/-!
  `K4D9Y.Graph`: **cell (5,2) at Δ = 9, band E ≤ 4** (E = number of C-edges avoiding U; w52d9/s52.py NEED = 29 + gen52.py;
  native, Neon review pending). As `K4D9V.cell51_9` with Σ n ≥ 29 + |F| and the tree `K4D9Y.w5_` closed by `W50Closes`
  and Lemma K4PCap (`K4C4`, `K4C3` from `K4D9S.Cap.k4pN/k3pN`; |N(v) \\ U| ≤ 9 − |N(v) ∩ U| = 4 + Σ_j b v j).
-/''', hdr, count=1, flags=re.S)
hdr = hdr.replace('namespace K4D9S', 'namespace K4D9Y')
out = hdr + lem + body + 'end K4D9Y\nend\n'
open(S + 'K4D9Y/Graph.lean', 'w').write(out); print('ok')
