import MathProofs.DyadicRank.StoredFastLoopPivot

/-! Each nonempty run in sorted order contains the entire fibre of
its quotient. A boundary never splits a column, even at equal keys. -/
namespace DyadicRank.StoredBit.FastLoop.Pivot
variable {a k : ℕ} {ks c : List ℕ} {cs : List (List ℕ)}

def label (a : ℕ) (c : List ℕ) := c.headD 0 / a

def Blocks (a : ℕ) : List (List ℕ) → Prop
  | [] => True
  | c :: cs => c ≠ [] ∧ (∀ x ∈ c, x/a = label a c) ∧
    (∀ x ∈ cs.flatten, label a c < x/a) ∧ Blocks a cs

theorem head_mem (hc : c ≠ []) : c.headD 0 ∈ c := by
  cases c <;> simp_all

theorem blocks (h : ks.Pairwise (· ≤ ·)) : Blocks a (runs a ks) := by
  induction ks with
  | nil => trivial
  | cons k ks ih =>
    obtain ⟨hle,ht⟩ := List.pairwise_cons.mp h
    have hb := ih ht
    have hf := (runs_spec a ks).1
    rw [runs]
    cases he : runs a ks with
    | nil => simp [Blocks, label]
    | cons c cs =>
      rw [he, Blocks] at hb
      rw [he, List.flatten_cons] at hf
      obtain ⟨hn,hc,hl,hs⟩ := hb
      have hk : k/a ≤ label a c :=
        Nat.div_le_div_right (hle _ (hf ▸ List.mem_append_left _ (head_mem hn)))
      dsimp only
      split
      · rename_i heq
        change k/a = label a c at heq
        refine ⟨List.cons_ne_nil _ _, ?_, ?_, hs⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · rfl
          · exact (hc x hx).trans heq.symm
        · intro x hx
          exact heq.trans_lt (hl x hx)
      · rename_i hne
        have hlt : k/a < label a c := lt_of_le_of_ne hk hne
        refine ⟨List.cons_ne_nil _ _, by simp [label], ?_, hn,hc,hl,hs⟩
        intro x hx
        rw [List.flatten_cons] at hx
        rcases List.mem_append.mp hx with hx | hx
        · exact hlt.trans_eq (hc x hx).symm
        · exact hlt.trans (hl x hx)

def fibre (a j : ℕ) (keys : List ℕ) := keys.filter fun k => decide (k/a = j)

theorem whole (h : Blocks a cs) (hc : c ∈ cs) :
    c ≠ [] ∧ fibre a (label a c) cs.flatten = c := by
  induction cs with
  | nil => contradiction
  | cons b bs ih =>
    obtain ⟨hb,he,hl,ht⟩ := h
    rw [List.flatten_cons, fibre, List.filter_append]
    rcases List.mem_cons.mp hc with rfl | hc
    · refine ⟨hb, ?_⟩
      rw [List.filter_eq_self.mpr (fun x hx => decide_eq_true (he x hx)),
        List.filter_eq_nil_iff.mpr (fun x hx => by simpa using (hl x hx).ne'), List.append_nil]
    · obtain ⟨hn,hf⟩ := ih ht hc
      have hlt : label a b < label a c :=
        hl _ (List.mem_flatten.mpr ⟨c,hc,head_mem hn⟩)
      refine ⟨hn, ?_⟩
      rw [List.filter_eq_nil_iff.mpr (fun x hx => by simp [he x hx, hlt.ne]), List.nil_append]
      exact hf

theorem column_perm (hc : c ∈ columns a ks) :
    c ≠ [] ∧ c.Perm (fibre a (label a c) ks) := by
  have hs : (ks.mergeSort fun x y => x ≤ y).Pairwise (· ≤ ·) :=
    List.pairwise_mergeSort' (r := (· ≤ ·)) ks
  obtain ⟨hn,h⟩ := whole (blocks (a := a) hs) hc
  rw [(runs_spec ..).1] at h
  refine ⟨hn, List.Perm.trans (List.Perm.of_eq h.symm) ?_⟩
  exact (List.mergeSort_perm ks (fun x y => x ≤ y)).filter (fun x => decide (x/a = label a c))

end DyadicRank.StoredBit.FastLoop.Pivot
