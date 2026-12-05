module

public import K4D9U3.CertW

/-!
K4D9U3.CertE — single-clause `.fullD` leaves over the de-duplicated cover list `DFE` (native, Neon review pending).
Core Lean only; CertX/CertW unchanged. `covE` is `covD` (CertX) except that the second branch (e.2 taken because e.1 is
not) also forbids e.1 below it (`B ||| 2 ^ e.1`), as suggested in REVIEW_WD1.md (Ask 3, #1). `covE_sound`: every
hamfree S avoiding B that covers `es` contains some `d ∈ covE c B es cur` (given `cur ⊆ S`). Hence `adm_DFE`, and the
family-(1)/(2) clause arguments of `wD_sound` go through verbatim with `DFE` in place of `DF` (`wcheck_of_wD1E/2E`).
-/

@[expose] public section
namespace K4D9U3
open K4D9C3

def covE (c : Ctx) : Nat → List (Nat × Nat) → Nat → List Nat
  | _, [], cur => [cur]
  | B, e :: es, cur =>
    if mem cur e.1 || mem cur e.2 then covE c B es cur
    else
      (if !mem B e.1 && c.hamfree (cur ||| 2 ^ e.1) then covE c B es (cur ||| 2 ^ e.1) else []) ++
      (if !mem B e.2 && c.hamfree (cur ||| 2 ^ e.2) then covE c (B ||| 2 ^ e.1) es (cur ||| 2 ^ e.2) else [])

theorem covE_sound (c : Ctx) (S : Nat) (hH : c.hamfree S = true) :
    ∀ (es : List (Nat × Nat)) (B cur : Nat), (∀ i, mem S i = true → mem B i = false) → SubX cur S →
      (∀ e ∈ es, (mem S e.1 || mem S e.2) = true) → ∃ d ∈ covE c B es cur, SubX d S := by
  intro es
  induction es with
  | nil => intro B cur _ hc _; exact ⟨cur, by simp [covE], hc⟩
  | cons e es ih =>
    intro B cur hB hc hes
    have hes' : ∀ e' ∈ es, (mem S e'.1 || mem S e'.2) = true := fun e' he' => hes e' (List.mem_cons_of_mem _ he')
    unfold covE
    split
    · exact ih B cur hB hc hes'
    · by_cases h1 : mem S e.1 = true
      · have hs := sub_or_pow hc h1
        obtain ⟨d, hd, hds⟩ := ih B _ hB hs hes'
        refine ⟨d, List.mem_append_left _ ?_, hds⟩
        rw [if_pos]; exact hd
        rw [hB _ h1, hamfree_subX c hH hs]; rfl
      · have he := hes e (by simp)
        have h2 : mem S e.2 = true := by
          rw [Bool.or_eq_true] at he
          rcases he with he | he
          · exact absurd he h1
          · exact he
        have hB' : ∀ i, mem S i = true → mem (B ||| 2 ^ e.1) i = false := by
          intro i hi
          rw [mem_orX, mem_two_pow, hB i hi, Bool.false_or, decide_eq_false_iff_not]
          intro hei; subst hei; exact h1 hi
        have hs := sub_or_pow hc h2
        obtain ⟨d, hd, hds⟩ := ih (B ||| 2 ^ e.1) _ hB' hs hes'
        refine ⟨d, List.mem_append_right _ ?_, hds⟩
        rw [if_pos]; exact hd
        rw [hB _ h2, hamfree_subX c hH hs]; rfl

def DFE (c : Ctx) (asg : List (Nat × Nat)) (u : Nat) : List Nat := covE c (c.bmask asg u) (unc c asg u) 0

theorem adm_DFE (c : Ctx) (asg : List (Nat × Nat)) (u S : Nat) (hS : S ∈ c.adm asg u) : ∃ d ∈ DFE c asg u, SubX d S := by
  unfold Ctx.adm at hS
  simp only [List.mem_filter, Bool.and_eq_true] at hS
  obtain ⟨_, ⟨⟨hSB, hH⟩, hcov⟩, _⟩ := hS
  apply covE_sound c S hH _ _ _ (fun i hi => mem_false_of_and_zero hSB hi)
  · intro i hi; rw [mem_zeroX] at hi; exact absurd hi (by decide)
  · intro e he
    unfold unc at he
    rw [List.mem_filter] at he
    obtain ⟨he, hu⟩ := he
    unfold Ctx.coverOK at hcov
    have := List.all_eq_true.1 hcov e he
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hu
    rw [hu.1, hu.2] at this
    simpa using this

/-- family-(1) clause of `wD` at one `u`, over `DFE` -/
def wD1E (c : Ctx) (asg : List (Nat × Nat)) (u : Nat) : Bool :=
  let nW := fun u => c.m.getD u 0 - cntU c asg u
  let free := (List.range c.q).foldl (fun s b => s + (9 - popc 3 (lookup asg b) - getL c.degQ b)) 0
  decide (nW u > 0) && (DFE c asg u).all fun d => decide (nW u * popc c.q d > free)

/-- family-(2) clause of `wD` at one pair `(u, v)`, over `DFE` -/
def wD2E (c : Ctx) (asg : List (Nat × Nat)) (u v : Nat) : Bool :=
  let nW := fun u => c.m.getD u 0 - cntU c asg u
  gate (nW u) (nW v) u v && (DFE c asg u).all fun d => (DFE c asg v).all fun d' => !c.compat u d v d'

/-- soundness: the family-(1)/(2) branches of `wD_sound` (CertX.lean:200–257) with `adm_DFE` for `adm_DF`; the `isEmpty`
disjunct of family (1) is dropped (`[].all p = true` covers it). -/
theorem wcheck_of_wD1E (c : Ctx) (asg : List (Nat × Nat)) (u : Nat) (hu : u < 3) (h : wD1E c asg u = true) :
    c.wcheck asg = false := by
  unfold wD1E at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨hpos, hc⟩ := h
  unfold Ctx.wcheck
  dsimp only
  split
  · rfl
  · rw [if_pos]
    refine List.any_eq_true.2 ⟨u, List.mem_range.2 hu, ?_⟩
    simp only [Bool.and_eq_true, Bool.or_eq_true]
    refine ⟨hpos, ?_⟩
    by_cases hA : c.adm asg u = []
    · left; rw [hA]; rfl
    · right
      have hne : (c.adm asg u).map (popc c.q) ≠ [] := by
        intro h0; exact hA (List.map_eq_nil_iff.1 h0)
      have hm := minL_mem _ hne
      rw [List.mem_map] at hm
      obtain ⟨S, hS, hSeq⟩ := hm
      obtain ⟨d, hd, hds⟩ := adm_DFE c asg u S hS
      have h1 := of_decide_eq_true (List.all_eq_true.1 hc d hd)
      have h2 := popc_sub hds c.q
      rw [← hSeq]
      apply decide_eq_true
      have := Nat.mul_le_mul_left (c.m.getD u 0 - cntU c asg u) h2
      simp only [cntU] at h1 this ⊢
      omega

theorem wcheck_of_wD2E (c : Ctx) (asg : List (Nat × Nat)) (u v : Nat) (hu : u < 3) (hv : v < 3)
    (h : wD2E c asg u v = true) : c.wcheck asg = false := by
  unfold wD2E at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨hg, hall⟩ := h
  unfold Ctx.wcheck
  dsimp only
  split
  · rfl
  · split
    · rfl
    · rw [Bool.eq_false_iff]; intro hA
      have h1 := List.all_eq_true.1 (List.all_eq_true.1 hA u (List.mem_range.2 hu)) v (List.mem_range.2 hv)
      unfold gate at hg
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hg
      obtain ⟨⟨g1, g2⟩, g3⟩ := hg
      simp only [cntU] at g1 g2 g3 hall
      rw [if_neg (fun hh => Bool.noConfusion (hh.symm.trans g1)), if_neg (fun hh => Bool.noConfusion (hh.symm.trans g2)), if_neg (fun hh => Bool.noConfusion (hh.symm.trans g3))] at h1
      obtain ⟨S, hS, hST⟩ := List.any_eq_true.1 h1
      obtain ⟨T, hT, hc⟩ := List.any_eq_true.1 hST
      obtain ⟨d, hd, hds⟩ := adm_DFE c asg u S hS
      obtain ⟨d', hd', hds'⟩ := adm_DFE c asg v T hT
      have := List.all_eq_true.1 (List.all_eq_true.1 hall d hd) d' hd'
      rw [compat_sub c hc hds hds'] at this
      exact absurd this (by decide)

theorem recL_nil_wD1E (c : Ctx) (asg : List (Nat × Nat)) (u : Nat) (hu : u < 3) (h : wD1E c asg u = true) :
    c.recL [] asg = false := by
  unfold Ctx.recL; exact wcheck_of_wD1E c asg u hu h

theorem recL_nil_wD2E (c : Ctx) (asg : List (Nat × Nat)) (u v : Nat) (hu : u < 3) (hv : v < 3)
    (h : wD2E c asg u v = true) : c.recL [] asg = false := by
  unfold Ctx.recL; exact wcheck_of_wD2E c asg u v hu hv h

end K4D9U3
end
