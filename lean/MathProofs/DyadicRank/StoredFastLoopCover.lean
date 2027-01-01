import MathProofs.DyadicRank.StoredFastLoopSample

/-! The unvisited runs cover the support of the residual. This is
preserved by a successful pivot and by a vanishing sampled column. -/
namespace DyadicRank.StoredBit.FastLoop.Pivot
open Matrix
variable {q a n : ℕ} {xs c : List ℕ} {N : Rows} {t : Shore} {cs : List (List ℕ)}

def Covered {K : Type} [Zero K] (A : Matrix (Fin a) (Fin n) K) (cs : List (List ℕ)) :=
  ∀ j : Fin n, (∀ c ∈ cs, label a c ≠ j.val) → ∀ i, A i j = 0

theorem label_lt (ht : t.2 ≤ n) (hc : c ∈ columns xs.length (keys N t xs)) :
    label xs.length c < n := by
  obtain ⟨hn,hp⟩ := column_perm hc
  have hm := (List.mem_filter.mp (hp.mem_iff.mp (head_mem hn))).1
  have h := inspect_key (N := N) (xs := xs) t (le_max_left _ t.2)
    (le_max_right xs.length _) (i := 0) (by simp) hm
  exact h.2.2.1.trans_le ht

theorem missing {ks : List ℕ} (h : ∀ c ∈ columns a ks, label a c ≠ q) :
    fibre a q ks = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro k hk he
  have hm : k ∈ (columns a ks).flatten := by
    rw [columns, (runs_spec ..).1]
    exact (List.mergeSort_perm ..).mem_iff.mpr hk
  obtain ⟨c,hc,hk'⟩ := List.mem_flatten.mp hm
  have hl := of_decide_eq_true (List.mem_filter.mp ((column_perm hc).2.mem_iff.mp hk')).2
  exact h c hc (hl.symm.trans (of_decide_eq_true he))

variable [Fact q.Prime]

theorem start_cover (hn : simple N xs) :
    Covered ((1 : Matrix (Fin xs.length) (Fin xs.length) (ZMod q)) * panel (ZMod q) n N t xs) (columns xs.length (keys N t xs)) := by
  intro j hj i
  rw [← dot (t := t) hn (initial (q := q) _) i j, missing hj, List.map_nil, List.sum_nil]

theorem pass_cover {A : Matrix (Fin a) (Fin n) (ZMod q)}
    (h : Covered A (c :: cs)) {j : Fin n} (hj : j.val = label a c)
    (hz : ∀ x, A x j = 0) : Covered A cs := by
  intro y hy
  by_cases he : y = j
  · exact he.symm ▸ hz
  · apply h
    intro d hd
    rcases List.mem_cons.mp hd with rfl | hd
    · exact fun e => he (Fin.ext (e.symm.trans hj.symm))
    · exact hy d hd

theorem clear_cover {A : Matrix (Fin a) (Fin n) (ZMod q)}
    (h : Covered A (c :: cs)) {j : Fin n} (hj : j.val = label a c)
    {i : Fin a} (hp : A i j ≠ 0) : Covered (residual A i j) cs := by
  refine pass_cover ?_ hj (fun x => by simp [residual,div_self hp])
  intro y hy x
  simp [residual,h y hy]

end DyadicRank.StoredBit.FastLoop.Pivot
