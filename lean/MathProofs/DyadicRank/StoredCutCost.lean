import MathProofs.DyadicRank.StoredDagSimple

/-! Work in the ring of functions of the entire input. A cost certificate
gives one formula and the extra keys needed above a shared pool. Pool
entries are syntax, never oracles for the functions they compute. -/
noncomputable section
namespace DyadicRank.StoredCut
open Finset Tape Tape.Ram
open StoredDag (keys)
open scoped Classical

abbrev Scalar (I K : Type) := (I → K) → K
abbrev Pool (I : Type) := Finset (Formula I)

variable {I K : Type} [CommRing K] {U V : Pool I} {a b : ℕ} {f g : Scalar I K}

def Can (U : Pool I) (a : ℕ) (f : Scalar I K) : Prop :=
  ∃ (t : Formula I) (s : Pool I), SimpleFormula t ∧ (∀ x, Formula.value x t = f x) ∧
    keys t ⊆ U ∪ s ∧ s.card ≤ a

theorem Can.mono (h : Can U a f) (hu : U ⊆ V) (ha : a ≤ b) : Can V b f := by
  obtain ⟨t,s,ht,he,hk,hs⟩ := h
  exact ⟨t,s,ht,he,hk.trans (union_subset_union hu (Subset.refl _)),hs.trans ha⟩

theorem Can.raise (h : Can U a f) (ha : a ≤ b) : Can U b f :=
  h.mono (Subset.refl _) ha

theorem Can.paid (h : Can U a f) : ∃ s : Pool I, s.card ≤ a ∧ Can (U ∪ s) 0 f := by
  obtain ⟨t,s,ht,he,hk,hs⟩ := h
  exact ⟨s,hs,t,∅,ht,he,by simpa using hk,by simp⟩

theorem Can.release (h : Can (U ∪ V) a f) (hv : V.card ≤ b) : Can U (b+a) f := by
  obtain ⟨t,s,ht,he,hk,hs⟩ := h
  exact ⟨t,V ∪ s,ht,he,by rwa [← union_assoc],
    (card_union_le _ _).trans (Nat.add_le_add hv hs)⟩

theorem Can.binary (hf : Can U a f) (hg : Can U b g) (m : Bool) :
    Can U (a+b+1) (if m then f*g else f+g) := by
  obtain ⟨t,s,ht,he,hk,hs⟩ := hf
  obtain ⟨u,v,hu,hd,hl,hv⟩ := hg
  refine ⟨.node m t u,insert (.node m t u) (s ∪ v),⟨ht,hu⟩,?_,?_,
    (card_insert_le _ _).trans (Nat.succ_le_succ
      ((card_union_le _ _).trans (Nat.add_le_add hs hv)))⟩
  · intro x
    cases m <;> simp [Formula.value,he,hd]
  · intro e h
    rw [keys] at h
    rcases mem_insert.mp h with rfl | h
    · exact mem_union_right _ (mem_insert_self _ _)
    rcases mem_union.mp h with h | h
    · have := hk h
      simp only [mem_union,mem_insert] at this ⊢
      tauto
    · have := hl h
      simp only [mem_union,mem_insert] at this ⊢
      tauto

theorem Can.add (hf : Can U a f) (hg : Can U b g) : Can U (a+b+1) (f+g) :=
  hf.binary hg false

theorem Can.mul (hf : Can U a f) (hg : Can U b g) : Can U (a+b+1) (f*g) :=
  hf.binary hg true

theorem input (U : Pool I) (i : I) : Can U 0 (fun x : I → K => x i) :=
  ⟨.leaf i,∅,True.intro,fun _ => rfl,by simp [keys],by simp⟩

theorem lit (U : Pool I) (z : ℤ) (h : z = 0 ∨ z = 1 ∨ z = -1) :
    Can U 1 (fun _ : I → K => (z : K)) :=
  ⟨.lit z,{.lit z},h,fun _ => rfl,by simp [keys],by simp⟩

theorem zero (U : Pool I) : Can U 1 (0 : Scalar I K) := by
  change Can U 1 (fun _ : I → K => (0 : K))
  simpa using (lit (K := K) U 0 (Or.inl rfl))

theorem one (U : Pool I) : Can U 1 (1 : Scalar I K) := by
  change Can U 1 (fun _ : I → K => (1 : K))
  simpa using (lit (K := K) U 1 (Or.inr (Or.inl rfl)))

theorem Can.sub (hf : Can U a f) (hg : Can U b g) : Can U (a+(1+b+1)+1) (f-g) := by
  have h : Can U 1 (-1 : Scalar I K) := by
    change Can U 1 (fun _ : I → K => (-1 : K))
    simpa using (lit (K := K) U (-1) (Or.inr (Or.inr rfl)))
  simpa only [neg_one_mul,sub_eq_add_neg] using hf.add (h.mul hg)

end DyadicRank.StoredCut
