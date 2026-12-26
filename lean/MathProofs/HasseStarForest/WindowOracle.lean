import MathProofs.HasseStarForest.AnchorPartition

namespace HasseStarForest.WindowOracle
open AnchorPartition OracleResidue IntervalStarHasse
noncomputable section
open scoped Classical

variable {X A : Type*} [Fintype X] [Fintype A] (a : A ↪ X) (g : Label A)

abbrev Outside := {x : X // x ∉ Set.range a}
abbrev Query := Node (Fintype.card A + 1) (Outside a) (fun _ => Empty) (fun _ => Empty)

def read : Query a → Option X
  | .anchor i => ((finSuccEquiv _ i).map fun j => a (g.symm j))
  | .root e => some e.val
  | .pred _ l | .dummy _ l => nomatch l

omit [Fintype X] in
theorem bijective : Function.Bijective (read a g) := by
  constructor
  · intro x y
    cases x <;> cases y <;> try contradiction
    · intro h
      congr 1
      apply (finSuccEquiv _).injective
      exact Option.map_injective (a.injective.comp g.symm.injective) h
    · rename_i i e
      induction i using Fin.cases with
      | zero => simp [read]
      | succ i => simp [read]; intro h; exact (e.property ⟨_, h⟩).elim
    · rename_i e i
      induction i using Fin.cases with
      | zero => simp [read]
      | succ i => simp [read]; intro h; exact (e.property ⟨_, h.symm⟩).elim
    · simp [read, Subtype.val_inj]
  · rintro (_ | x)
    · exact ⟨.anchor 0, by simp [read]⟩
    by_cases h : x ∈ Set.range a
    · obtain ⟨i, rfl⟩ := h
      exact ⟨.anchor (g i).succ, by simp [read]⟩
    · exact ⟨.root ⟨x, h⟩, rfl⟩

def decode := Equiv.ofBijective _ (bijective a g)

instance queryFinite : Fintype (Query a) :=
  Fintype.ofEquiv (Option X) (decode a (Fintype.equivFin A)).symm

theorem size : Fintype.card (Query a) = Fintype.card X + 1 :=
  (Fintype.card_congr (decode a (Fintype.equivFin A))).trans (Fintype.card_option)

def lift (f : Label X) : Label (Query a) :=
  (decode a g).trans (f.optionCongr.trans ((finSuccEquiv _).symm.trans (finCongr (size a).symm)))

theorem lift_inj : Function.Injective (lift a g) := by
  intro f h he
  apply Equiv.optionCongr_injective
  ext x : 1
  have hx := Equiv.congr_fun he ((decode a g).symm x)
  simpa [lift] using hx

theorem lift_range (q : Label (Query a)) (h : (q (.anchor 0)).val = 0) :
    ∃ f : Label X, lift a g f = q := by
  let t := (finSuccEquiv (Fintype.card X)).symm.trans (finCongr (size a).symm)
  let e := (decode a g).symm.trans (q.trans t.symm)
  have hz : e none = none := by
    have hn : (decode a g).symm none = .anchor 0 :=
      (decode a g).symm_apply_eq.mpr (by simp [decode, read])
    change t.symm (q ((decode a g).symm none)) = _
    rw [hn, Equiv.symm_apply_eq]
    apply Fin.ext
    simpa [t] using h
  have he : e.removeNone.optionCongr = e := by
    ext x : 1
    cases x with
    | none => simpa using hz.symm
    | some x =>
      apply Equiv.removeNone_some
      cases hx : e (some x) with
      | none => have he := e.injective (hx.trans hz.symm); contradiction
      | some y => exact ⟨y, rfl⟩
  refine ⟨e.removeNone, ?_⟩
  unfold lift
  rw [he]
  ext x : 1
  change t (t.symm (q ((decode a g).symm (decode a g x)))) = _
  simp

variable [PartialOrder X]

def src (e : Outside a) : Fin (Fintype.card A + 1) :=
  match lastBelow a g e.val with
  | none => 0
  | some i => (g i).succ

def dst (e : Outside a) := (firstAbove a g e.val).map fun i => (g i).succ

def rel : Query a → Query a → Prop :=
  oracleLe (src a g) (dst a g) (fun _ => Empty) (fun _ => Empty)

theorem bottom (q : LinearExtensions (Query a) (rel a g)) :
    (q.val (.anchor 0)).val = 0 := by
  have hc (i : Fin (Fintype.card A + 1)) : q.val (.anchor 0) ≤ q.val (.anchor i) :=
    q.property _ _ (OraclePolytope.anchor_chain _ _ _ i.val i.isLt (Nat.zero_le _))
  have hb (x : Query a) : q.val (.anchor 0) ≤ q.val x := by
    cases x with
    | anchor i => exact hc i
    | root e => exact le_trans (hc (src a g e)) (q.property _ _ (.single (.enters e)))
    | pred _ l | dummy _ l => contradiction
  have hn : 0 < Fintype.card (Query a) := by rw [size]; omega
  obtain ⟨x, hx⟩ := q.val.surjective ⟨0, hn⟩
  exact Nat.eq_zero_of_le_zero (Fin.le_def.mp ((hb x).trans hx.le))

omit [PartialOrder X] in
theorem chain_val (f : Label X) (i : A) :
    (lift a g f (.anchor (g i).succ)).val = (f (a i)).val + 1 := by
  simp [lift, decode, read]

omit [PartialOrder X] in
theorem root_val (f : Label X) (e : Outside a) :
    (lift a g f (.root e)).val = (f e.val).val + 1 := by
  simp [lift, decode, read]

omit [PartialOrder X] in
theorem zero_val (f : Label X) : (lift a g f (.anchor 0)).val = 0 := by
  simp [lift, decode, read]

def compatible : Prop :=
  (∀ i j, lastBelow a g (a i) = some j → g j ≤ g i) ∧
  (∀ i j, firstAbove a g (a i) = some j → g i ≤ g j)

omit [PartialOrder X] in
theorem chain_iff (f : Label X) (hc : ∀ i j, g i ≤ g j → f (a i) ≤ f (a j)) (i j : A) :
    f (a i) ≤ f (a j) ↔ g i ≤ g j := by
  rw [← compress_le a f, (compress_eq a f g).mpr hc]

theorem respects (f : Label X) :
    windows a g f ↔ compatible a g ∧
      ∀ x y, rel a g x y → lift a g f x ≤ lift a g f y := by
  constructor
  · rintro ⟨hc, hl, hu⟩
    refine ⟨⟨fun i j h => (chain_iff a g f hc j i).mp (hl _ _ h),
      fun i j h => (chain_iff a g f hc i j).mp (hu _ _ h)⟩, ?_⟩
    have hm : Monotone (fun i => lift a g f (.anchor i)) := by
      intro i j hij
      induction i using Fin.cases with
      | zero => simp [Fin.le_def, zero_val]
      | succ i =>
        induction j using Fin.cases with
        | zero => simp at hij
        | succ j =>
          obtain ⟨i, rfl⟩ := g.surjective i
          obtain ⟨j, rfl⟩ := g.surjective j
          simpa only [Fin.le_def, chain_val, root_val, Nat.add_le_add_iff_right] using
            (Fin.le_def.mp (hc i j (Fin.succ_le_succ_iff.mp hij)))
    intro x y h
    induction h with
    | refl => exact le_rfl
    | tail _ h ih =>
      apply le_trans ih
      cases h with
      | anchorNext i hi => exact hm (by simp [Fin.le_def])
      | enters e =>
        unfold src
        cases he : lastBelow a g e.val with
        | none => simp [Fin.le_def, zero_val]
        | some i => simpa only [Fin.le_def, chain_val, root_val, Nat.add_le_add_iff_right] using Fin.le_def.mp (hl _ _ he)
      | exits e j hj =>
        obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.mp hj
        simpa only [Fin.le_def, chain_val, root_val, Nat.add_le_add_iff_right] using Fin.le_def.mp (hu _ _ hi)
      | ownPred _ l | dummyIn _ l => contradiction
  · rintro ⟨⟨hl, hu⟩, h⟩
    have hc (i j : A) (hij : g i ≤ g j) : f (a i) ≤ f (a j) := by
      have hh := h _ _ (OraclePolytope.anchor_chain _ _ (g i).succ (g j).succ.val
        (g j).succ.isLt (Fin.succ_le_succ_iff.mpr hij))
      change lift a g f (.anchor (g i).succ) ≤ lift a g f (.anchor (g j).succ) at hh
      simpa only [Fin.le_def, chain_val, root_val, Nat.add_le_add_iff_right] using hh
    refine ⟨hc, ?_, ?_⟩
    · intro x i hi
      by_cases hx : x ∈ Set.range a
      · obtain ⟨j, rfl⟩ := hx
        exact hc _ _ (hl _ _ hi)
      let e : Outside a := ⟨x, hx⟩
      have he : src a g e = (g i).succ := by simp [src, e, hi]
      have hh := h _ _ (.single (.enters e))
      rw [he] at hh
      simpa only [Fin.le_def, chain_val, root_val, Nat.add_le_add_iff_right] using hh
    · intro x i hi
      by_cases hx : x ∈ Set.range a
      · obtain ⟨j, rfl⟩ := hx
        exact hc _ _ (hu _ _ hi)
      let e : Outside a := ⟨x, hx⟩
      have he : dst a g e = some (g i).succ := by simp [dst, e, hi]
      have hh := h _ _ (.single (.exits e _ he))
      simpa only [Fin.le_def, chain_val, root_val, Nat.add_le_add_iff_right] using hh

/-- Reject anchor conflicts and empty intervals before counting. -/
def valid : Prop := compatible a g ∧ Cut.Forward (src a g) (dst a g)

theorem valid_of_windows {f : Label X} (hw : windows a g f) : valid a g := by
  obtain ⟨hc, h⟩ := (respects a g f).mp hw
  refine ⟨hc, Cut.Forward.of_lt ?_⟩
  intro e j hj
  by_contra! hle
  have h₁ := h _ _ (.single (.enters e))
  have h₂ := h _ _ (.single (.exits e j hj))
  have h₃ := h _ _ (OraclePolytope.anchor_chain _ _ j _ (src a g e).isLt hle)
  have he := (lift a g f).injective (le_antisymm h₁ (h₂.trans h₃))
  contradiction

theorem count_branch :
    Nat.card {f : Label X // windows a g f} =
      if valid a g then Nat.card (LinearExtensions (Query a) (rel a g)) else 0 := by
  split
  next hv =>
    let F : {f : Label X // windows a g f} → LinearExtensions (Query a) (rel a g) :=
      fun f => ⟨lift a g f.val, ((respects a g _).mp f.property).2⟩
    apply Nat.card_congr (Equiv.ofBijective F ?_)
    constructor
    · exact fun _ _ he => Subtype.ext (lift_inj a g (congrArg Subtype.val he))
    · intro q
      obtain ⟨f, hf⟩ := lift_range a g q.val (bottom a g q)
      refine ⟨⟨f, (respects a g f).mpr ⟨hv.1, ?_⟩⟩, Subtype.ext hf⟩
      rw [hf]
      exact q.property
  next hv =>
    let : IsEmpty {f : Label X // windows a g f} :=
      ⟨fun f => hv (valid_of_windows a g f.property)⟩
    simp

/-- One extra anchor and one extra label suffice for a supplied Hasse vertex cover. -/
theorem count_oracles (h : ∀ x y, x ⋖ y → x ∈ Set.range a ∨ y ∈ Set.range a) :
    Nat.card (LinearExtensions X (· ≤ ·)) =
      ∑ g : Label A, if valid a g then Nat.card (LinearExtensions (Query a) (rel a g)) else 0 := by
  rw [count_windows a h]
  exact Finset.sum_congr rfl fun g _ => count_branch a g

end
end HasseStarForest.WindowOracle
