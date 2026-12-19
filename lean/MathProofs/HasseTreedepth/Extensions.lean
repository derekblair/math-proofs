import Mathlib.Data.List.Permutation
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Consecutive
import Mathlib.Order.Defs.Unbundled
import Mathlib.Tactic.Ring

/-!
# Linear extensions of finite sets

Fix a strict order `lt` on a type `X`. A *linear extension* of a finite set `S ⊆ X` is a
word that lists every element of `S` exactly once and never lists an element after an element
strictly above it. `extCount lt S` is the number of linear extensions. All counting in the
Hasse-treedepth reduction goes through the following facts.

* `extCount_eq_sum_minimals`: a nonempty `S` is counted by its possible first letters.
* `extCount_union_of_separated`: if no element of `A` is comparable with an element of `B`,
  then `e(A ∪ B) = C(|A|+|B|, |A|) · e(A) · e(B)`.
* `extCount_union_of_below`: if every element of `A` is below every element of `B`,
  then `e(A ∪ B) = e(A) · e(B)`.
* `extCount_antichain`: an antichain `A` has `|A|!` extensions.
* `extCount_cut`: splitting at an element `z` sums over the admissible sets placed before `z`.
* `extCount_map`: the count only depends on the order induced on `S`.
* `prime_dvd_extCount_of_stick`: a separated block of `p - 1` elements forces `p ∣ e(S)` as
  soon as some other separated block has size prime to `p`.
-/

namespace HasseTreedepth

open Finset

section Words

variable {X : Type*} [DecidableEq X] (lt : X → X → Prop)

/-- `w` lists every element of `S` once and never places an element after one strictly
above it. -/
def IsExt (S : Finset X) (w : List X) : Prop :=
  w.Nodup ∧ (∀ x, x ∈ w ↔ x ∈ S) ∧ w.Pairwise (fun a b => ¬ lt b a)

open Classical in
/-- The finite set of linear extensions of `S`. -/
noncomputable def exts (S : Finset X) : Finset (List X) :=
  S.toList.permutations.toFinset.filter (IsExt lt S)

/-- The number of linear extensions of `S`. -/
noncomputable def extCount (S : Finset X) : ℕ := (exts lt S).card

variable {lt}

theorem mem_exts {S : Finset X} {w : List X} : w ∈ exts lt S ↔ IsExt lt S w := by
  classical
  unfold exts
  rw [Finset.mem_filter, List.mem_toFinset, List.mem_permutations]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  rw [List.perm_ext_iff_of_nodup h.1 (Finset.nodup_toList S)]
  intro x
  rw [h.2.1, Finset.mem_toList]

theorem exts_empty : exts lt (∅ : Finset X) = {[]} := by
  ext w
  rw [mem_exts, Finset.mem_singleton]
  constructor
  · rintro ⟨-, hmem, -⟩
    cases w with
    | nil => rfl
    | cons a w => exact absurd ((hmem a).1 List.mem_cons_self) (Finset.notMem_empty a)
  · rintro rfl
    exact ⟨List.nodup_nil, by simp, List.Pairwise.nil⟩

@[simp] theorem extCount_empty : extCount lt (∅ : Finset X) = 1 := by
  rw [extCount, exts_empty, Finset.card_singleton]

/-- At most `|S|!` words list `S`. -/
theorem extCount_le_factorial (S : Finset X) : extCount lt S ≤ S.card.factorial := by
  classical
  unfold extCount exts
  calc _ ≤ S.toList.permutations.toFinset.card := Finset.card_filter_le _ _
    _ ≤ S.toList.permutations.length := List.toFinset_card_le _
    _ = S.card.factorial := by rw [List.length_permutations, Finset.length_toList]

open Classical in
/-- The minimal elements of `S`. -/
noncomputable def minimals (lt : X → X → Prop) (S : Finset X) : Finset X :=
  S.filter (fun x => ∀ y ∈ S, ¬ lt y x)

omit [DecidableEq X] in
theorem mem_minimals {S : Finset X} {x : X} :
    x ∈ minimals lt S ↔ x ∈ S ∧ ∀ y ∈ S, ¬ lt y x := by
  classical
  unfold minimals
  exact Finset.mem_filter

omit [DecidableEq X] in
theorem minimals_subset (S : Finset X) : minimals lt S ⊆ S :=
  fun _ hx => (mem_minimals.1 hx).1

/-- Removing the first letter of an extension of a nonempty set. -/
theorem exts_eq_biUnion [Std.Irrefl lt] {S : Finset X} (hS : S.Nonempty) :
    exts lt S = (minimals lt S).biUnion (fun x => (exts lt (S.erase x)).image (List.cons x)) := by
  ext w
  rw [Finset.mem_biUnion, mem_exts]
  constructor
  · rintro ⟨hnd, hmem, hpw⟩
    cases w with
    | nil =>
      obtain ⟨y, hy⟩ := hS
      exact absurd ((hmem y).2 hy) List.not_mem_nil
    | cons x w =>
      rw [List.nodup_cons] at hnd
      rw [List.pairwise_cons] at hpw
      refine ⟨x, mem_minimals.2 ⟨(hmem x).1 List.mem_cons_self, fun y hy hyx => ?_⟩,
        Finset.mem_image.2 ⟨w, mem_exts.2 ⟨hnd.2, fun z => ?_, hpw.2⟩, rfl⟩⟩
      · rcases List.mem_cons.1 ((hmem y).2 hy) with rfl | hyw
        · exact irrefl_of lt y hyx
        · exact hpw.1 y hyw hyx
      · rw [Finset.mem_erase]
        constructor
        · intro hz
          exact ⟨fun h => hnd.1 (h ▸ hz), (hmem z).1 (List.mem_cons_of_mem _ hz)⟩
        · rintro ⟨hzx, hz⟩
          rcases List.mem_cons.1 ((hmem z).2 hz) with h | h
          · exact absurd h hzx
          · exact h
  · rintro ⟨x, hx, hw⟩
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hw
    obtain ⟨hnd, hmem, hpw⟩ := mem_exts.1 hu
    obtain ⟨hxS, hmin⟩ := mem_minimals.1 hx
    refine ⟨List.nodup_cons.2 ⟨fun h => ?_, hnd⟩, fun z => ?_, List.pairwise_cons.2 ⟨?_, hpw⟩⟩
    · exact (Finset.mem_erase.1 ((hmem x).1 h)).1 rfl
    · rw [List.mem_cons, hmem z, Finset.mem_erase]
      constructor
      · rintro (rfl | ⟨-, hz⟩)
        · exact hxS
        · exact hz
      · intro hz
        by_cases h : z = x
        · exact Or.inl h
        · exact Or.inr ⟨h, hz⟩
    · intro b hb
      exact hmin b (Finset.mem_of_mem_erase ((hmem b).1 hb))

/-- A nonempty set is counted by its possible first letters. -/
theorem extCount_eq_sum_minimals [Std.Irrefl lt] {S : Finset X} (hS : S.Nonempty) :
    extCount lt S = ∑ x ∈ minimals lt S, extCount lt (S.erase x) := by
  unfold extCount
  rw [exts_eq_biUnion hS, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun x _ => ?_
    exact Finset.card_image_of_injective _ (List.cons_injective)
  · intro x _ y _ hxy
    rw [Function.onFun, Finset.disjoint_left]
    intro w hw hw'
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 hw
    obtain ⟨u', -, h⟩ := Finset.mem_image.1 hw'
    exact hxy (List.cons.inj h).1.symm

omit [DecidableEq X] in
/-- Every nonempty finite set has a minimal element. -/
theorem minimals_nonempty [IsStrictOrder X lt] {S : Finset X} (hS : S.Nonempty) :
    (minimals lt S).Nonempty := by
  classical
  induction h : S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    obtain ⟨x, hx⟩ := hS
    by_cases hT : (S.filter (fun y => lt y x)).Nonempty
    · have hlt : (S.filter (fun y => lt y x)).card < n := by
        rw [← h]
        refine Finset.card_lt_card ⟨Finset.filter_subset _ _, fun hsub => ?_⟩
        exact irrefl_of lt x (Finset.mem_filter.1 (hsub hx)).2
      obtain ⟨m, hm⟩ := ih _ hlt hT rfl
      obtain ⟨hmT, hmin⟩ := mem_minimals.1 hm
      obtain ⟨hmS, hmx⟩ := Finset.mem_filter.1 hmT
      refine ⟨m, mem_minimals.2 ⟨hmS, fun y hy hym => ?_⟩⟩
      exact hmin y (Finset.mem_filter.2 ⟨hy, trans_of lt hym hmx⟩) hym
    · refine ⟨x, mem_minimals.2 ⟨hx, fun y hy hyx => hT ⟨y, ?_⟩⟩⟩
      exact Finset.mem_filter.2 ⟨hy, hyx⟩

/-- Every finite set has a linear extension. -/
theorem extCount_pos [IsStrictOrder X lt] (S : Finset X) : 0 < extCount lt S := by
  induction h : S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    rcases S.eq_empty_or_nonempty with rfl | hS
    · simp
    · rw [extCount_eq_sum_minimals (lt := lt) hS]
      obtain ⟨x, hx⟩ := minimals_nonempty (lt := lt) hS
      refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hx)
      refine ih _ ?_ _ rfl
      rw [← h]
      exact Finset.card_erase_lt_of_mem (minimals_subset S hx)

end Words

section Blocks

variable {X : Type*} [DecidableEq X] {lt : X → X → Prop}

/-- No element of `A` is comparable with an element of `B`. -/
def Separated (lt : X → X → Prop) (A B : Finset X) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, ¬ lt a b ∧ ¬ lt b a

omit [DecidableEq X] in
theorem Separated.mono {A A' B B' : Finset X} (h : Separated lt A B) (hA : A' ⊆ A)
    (hB : B' ⊆ B) : Separated lt A' B' :=
  fun a ha b hb => h a (hA ha) b (hB hb)

omit [DecidableEq X] in
theorem Separated.symm {A B : Finset X} (h : Separated lt A B) : Separated lt B A :=
  fun b hb a ha => ⟨(h a ha b hb).2, (h a ha b hb).1⟩

theorem Separated.union_left {A A' B : Finset X} (h : Separated lt A B) (h' : Separated lt A' B) :
    Separated lt (A ∪ A') B := by
  intro a ha b hb
  rcases Finset.mem_union.1 ha with ha | ha
  · exact h a ha b hb
  · exact h' a ha b hb

theorem minimals_union_of_separated {A B : Finset X} (hs : Separated lt A B) :
    minimals lt (A ∪ B) = minimals lt A ∪ minimals lt B := by
  ext x
  simp only [Finset.mem_union, mem_minimals]
  constructor
  · rintro ⟨hx | hx, hmin⟩
    · exact Or.inl ⟨hx, fun y hy => hmin y (Or.inl hy)⟩
    · exact Or.inr ⟨hx, fun y hy => hmin y (Or.inr hy)⟩
  · rintro (⟨hx, hmin⟩ | ⟨hx, hmin⟩)
    · refine ⟨Or.inl hx, fun y hy => ?_⟩
      rcases hy with hy | hy
      · exact hmin y hy
      · exact (hs x hx y hy).2
    · refine ⟨Or.inr hx, fun y hy => ?_⟩
      rcases hy with hy | hy
      · exact (hs y hy x hx).1
      · exact hmin y hy

/-- Interleaving two separated blocks. -/
theorem extCount_union_of_separated [Std.Irrefl lt] {A B : Finset X} (hd : Disjoint A B)
    (hs : Separated lt A B) :
    extCount lt (A ∪ B) = (A.card + B.card).choose A.card * extCount lt A * extCount lt B := by
  induction h : A.card + B.card using Nat.strong_induction_on generalizing A B with
  | _ n ih =>
    subst h
    rcases A.eq_empty_or_nonempty with rfl | hA
    · simp
    rcases B.eq_empty_or_nonempty with rfl | hB
    · simp
    have hAB : (A ∪ B).Nonempty := hA.mono Finset.subset_union_left
    have hAc : 1 ≤ A.card := Finset.card_pos.2 hA
    have hBc : 1 ≤ B.card := Finset.card_pos.2 hB
    rw [extCount_eq_sum_minimals (lt := lt) hAB, minimals_union_of_separated hs,
      Finset.sum_union (Finset.disjoint_of_subset_left (minimals_subset A)
        (Finset.disjoint_of_subset_right (minimals_subset B) hd))]
    have hleft : ∑ x ∈ minimals lt A, extCount lt ((A ∪ B).erase x) =
        (A.card - 1 + B.card).choose (A.card - 1) * extCount lt A * extCount lt B := by
      rw [extCount_eq_sum_minimals (lt := lt) hA, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hxA := minimals_subset A hx
      have hxB : x ∉ B := Finset.disjoint_left.1 hd hxA
      rw [Finset.erase_union_distrib, Finset.erase_eq_of_notMem hxB,
        ih (A.card - 1 + B.card) (by omega)
          (Finset.disjoint_of_subset_left (Finset.erase_subset _ _) hd)
          (hs.mono (Finset.erase_subset _ _) le_rfl)
          (by rw [Finset.card_erase_of_mem hxA]),
        Finset.card_erase_of_mem hxA]
    have hright : ∑ y ∈ minimals lt B, extCount lt ((A ∪ B).erase y) =
        (A.card + (B.card - 1)).choose A.card * extCount lt A * extCount lt B := by
      rw [extCount_eq_sum_minimals (lt := lt) hB, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y hy => ?_
      have hyB := minimals_subset B hy
      have hyA : y ∉ A := Finset.disjoint_right.1 hd hyB
      rw [Finset.erase_union_distrib, Finset.erase_eq_of_notMem hyA,
        ih (A.card + (B.card - 1)) (by omega)
          (Finset.disjoint_of_subset_right (Finset.erase_subset _ _) hd)
          (hs.mono le_rfl (Finset.erase_subset _ _))
          (by rw [Finset.card_erase_of_mem hyB])]
    rw [hleft, hright, ← add_mul, ← add_mul]
    congr 2
    obtain ⟨a, ha⟩ : ∃ a, A.card = a + 1 := ⟨A.card - 1, by omega⟩
    obtain ⟨b, hb⟩ : ∃ b, B.card = b + 1 := ⟨B.card - 1, by omega⟩
    rw [ha, hb, show a + 1 - 1 + (b + 1) = a + b + 1 by omega, show a + 1 - 1 = a by omega,
      show a + 1 + (b + 1 - 1) = a + b + 1 by omega,
      show a + 1 + (b + 1) = a + b + 1 + 1 by omega, Nat.choose_succ_succ' (a + b + 1) a]

/-- Stacking a block entirely below another block. -/
theorem extCount_union_of_below [IsStrictOrder X lt] {A B : Finset X} (hd : Disjoint A B)
    (hlt : ∀ a ∈ A, ∀ b ∈ B, lt a b) :
    extCount lt (A ∪ B) = extCount lt A * extCount lt B := by
  induction h : A.card using Nat.strong_induction_on generalizing A with
  | _ n ih =>
    rcases A.eq_empty_or_nonempty with rfl | hA
    · simp
    have hmin : minimals lt (A ∪ B) = minimals lt A := by
      ext x
      simp only [mem_minimals, Finset.mem_union]
      constructor
      · rintro ⟨hx | hx, hm⟩
        · exact ⟨hx, fun y hy => hm y (Or.inl hy)⟩
        · obtain ⟨a, ha⟩ := hA
          exact absurd (hlt a ha x hx) (hm a (Or.inl ha))
      · rintro ⟨hx, hm⟩
        refine ⟨Or.inl hx, fun y hy => ?_⟩
        rcases hy with hy | hy
        · exact hm y hy
        · exact fun hyx => irrefl_of lt x (trans_of lt (hlt x hx y hy) hyx)
    rw [extCount_eq_sum_minimals (lt := lt) (hA.mono Finset.subset_union_left), hmin,
      extCount_eq_sum_minimals (lt := lt) hA, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hxA := minimals_subset A hx
    have hxB : x ∉ B := Finset.disjoint_left.1 hd hxA
    rw [Finset.erase_union_distrib, Finset.erase_eq_of_notMem hxB]
    exact ih _ (by rw [← h]; exact Finset.card_erase_lt_of_mem hxA)
      (Finset.disjoint_of_subset_left (Finset.erase_subset _ _) hd)
      (fun a ha b hb => hlt a (Finset.mem_of_mem_erase ha) b hb) rfl

theorem extCount_singleton [Std.Irrefl lt] (x : X) : extCount lt ({x} : Finset X) = 1 := by
  have hm : minimals lt {x} = {x} := by
    ext y
    rw [mem_minimals, Finset.mem_singleton]
    constructor
    · exact And.left
    · rintro rfl
      refine ⟨rfl, fun z hz => ?_⟩
      rw [Finset.mem_singleton.1 hz]
      exact irrefl_of lt y
  rw [extCount_eq_sum_minimals (lt := lt) (Finset.singleton_nonempty x), hm, Finset.sum_singleton,
    Finset.erase_singleton, extCount_empty]

/-- An antichain is listed in every order. -/
theorem extCount_antichain [Std.Irrefl lt] {A : Finset X}
    (h : ∀ a ∈ A, ∀ b ∈ A, ¬ lt a b) : extCount lt A = A.card.factorial := by
  induction A using Finset.induction_on with
  | empty => simp
  | insert x A hx ih =>
    have hsep : Separated lt {x} A := by
      intro a ha b hb
      rw [Finset.mem_singleton] at ha
      subst ha
      exact ⟨h a (Finset.mem_insert_self _ _) b (Finset.mem_insert_of_mem hb),
        h b (Finset.mem_insert_of_mem hb) a (Finset.mem_insert_self _ _)⟩
    rw [Finset.card_insert_of_notMem hx, Finset.insert_eq,
      extCount_union_of_separated (Finset.disjoint_singleton_left.2 hx) hsep, extCount_singleton,
      ih (fun a ha b hb => h a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb)),
      Finset.card_singleton, Nat.choose_one_right, Nat.factorial_succ]
    ring

end Blocks

section Cut

variable {X : Type*} [DecidableEq X] {lt : X → X → Prop}

open Classical in
/-- The admissible sets of letters placed before `z` in a linear extension of `S`. -/
noncomputable def cuts (lt : X → X → Prop) (S : Finset X) (z : X) : Finset (Finset X) :=
  (S.erase z).powerset.filter (fun D =>
    (∀ x ∈ D, ∀ y ∈ S, lt y x → y ∈ D) ∧ (∀ y ∈ S, lt y z → y ∈ D) ∧ ∀ x ∈ D, ¬ lt z x)

theorem mem_cuts {S D : Finset X} {z : X} :
    D ∈ cuts lt S z ↔ D ⊆ S.erase z ∧ (∀ x ∈ D, ∀ y ∈ S, lt y x → y ∈ D) ∧
      (∀ y ∈ S, lt y z → y ∈ D) ∧ ∀ x ∈ D, ¬ lt z x := by
  classical
  unfold cuts
  rw [Finset.mem_filter, Finset.mem_powerset]

omit [DecidableEq X] in
private theorem append_cons_inj {z : X} :
    ∀ {u u' v v' : List X}, z ∉ u → z ∉ u' → u ++ z :: v = u' ++ z :: v' → u = u' ∧ v = v'
  | [], [], _, _, _, _, h => ⟨rfl, by simpa using h⟩
  | [], a :: u', _, _, _, h2, h => by
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      exact absurd (h.1 ▸ List.mem_cons_self) h2
  | a :: u, [], _, _, h1, _, h => by
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      exact absurd (h.1.symm ▸ List.mem_cons_self) h1
  | a :: u, a' :: u', _, _, h1, h2, h => by
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, h⟩ := h
      have := append_cons_inj (fun hz => h1 (List.mem_cons_of_mem _ hz))
        (fun hz => h2 (List.mem_cons_of_mem _ hz)) h
      exact ⟨by rw [this.1], this.2⟩

/-- Splitting a linear extension at `z`. -/
theorem exts_eq_biUnion_cuts [IsStrictOrder X lt] {S : Finset X} {z : X} (hz : z ∈ S) :
    exts lt S = (cuts lt S z).biUnion (fun D =>
      (exts lt D ×ˢ exts lt ((S \ D).erase z)).image (fun uv => uv.1 ++ z :: uv.2)) := by
  ext w
  rw [Finset.mem_biUnion]
  constructor
  · intro hw
    obtain ⟨hnd, hmem, hpw⟩ := mem_exts.1 hw
    obtain ⟨u, v, rfl⟩ := List.append_of_mem ((hmem z).2 hz)
    rw [List.nodup_append, List.nodup_cons] at hnd
    rw [List.pairwise_append, List.pairwise_cons] at hpw
    have hzu : z ∉ u := fun h => hnd.2.2 z h z List.mem_cons_self rfl
    refine ⟨u.toFinset, mem_cuts.2 ⟨fun x hx => ?_, fun x hx y hy hyx => ?_, fun y hy hyz => ?_,
      fun x hx hzx => ?_⟩, Finset.mem_image.2 ⟨(u, v), Finset.mem_product.2 ⟨mem_exts.2
        ⟨hnd.1, fun x => by rw [List.mem_toFinset], hpw.1⟩, mem_exts.2 ⟨hnd.2.1.2, fun x => ?_,
          hpw.2.1.2⟩⟩, rfl⟩⟩
    · rw [List.mem_toFinset] at hx
      exact Finset.mem_erase.2 ⟨fun h => hzu (h ▸ hx), (hmem x).1 (List.mem_append_left _ hx)⟩
    · rw [List.mem_toFinset] at hx ⊢
      rcases List.mem_append.1 ((hmem y).2 hy) with h | h
      · exact h
      · exact absurd hyx (hpw.2.2 x hx y h)
    · rw [List.mem_toFinset]
      rcases List.mem_append.1 ((hmem y).2 hy) with h | h
      · exact h
      · rcases List.mem_cons.1 h with rfl | h
        · exact absurd hyz (irrefl_of lt y)
        · exact absurd hyz (hpw.2.1.1 y h)
    · rw [List.mem_toFinset] at hx
      exact hpw.2.2 x hx z List.mem_cons_self hzx
    · rw [Finset.mem_erase, Finset.mem_sdiff, List.mem_toFinset]
      constructor
      · intro hx
        refine ⟨fun h => hnd.2.1.1 (h ▸ hx), (hmem x).1 (List.mem_append_right _
          (List.mem_cons_of_mem _ hx)), fun h => hnd.2.2 x h x (List.mem_cons_of_mem _ hx) rfl⟩
      · rintro ⟨hxz, hxS, hxu⟩
        rcases List.mem_append.1 ((hmem x).2 hxS) with h | h
        · exact absurd h hxu
        · rcases List.mem_cons.1 h with h | h
          · exact absurd h hxz
          · exact h
  · rintro ⟨D, hD, hw⟩
    obtain ⟨⟨u, v⟩, huv, rfl⟩ := Finset.mem_image.1 hw
    obtain ⟨hu, hv⟩ := Finset.mem_product.1 huv
    obtain ⟨hund, humem, hupw⟩ := mem_exts.1 hu
    obtain ⟨hvnd, hvmem, hvpw⟩ := mem_exts.1 hv
    obtain ⟨hDS, hdown, hbelow, habove⟩ := mem_cuts.1 hD
    have hzD : z ∉ D := fun h => (Finset.mem_erase.1 (hDS h)).1 rfl
    refine mem_exts.2 ⟨?_, fun x => ?_, ?_⟩
    · rw [List.nodup_append, List.nodup_cons]
      refine ⟨hund, ⟨fun h => ?_, hvnd⟩, fun a ha b hb hab => ?_⟩
      · exact (Finset.mem_erase.1 ((hvmem z).1 h)).1 rfl
      · subst hab
        rcases List.mem_cons.1 hb with h | h
        · exact hzD (h ▸ (humem a).1 ha)
        · exact (Finset.mem_sdiff.1 (Finset.mem_erase.1 ((hvmem a).1 h)).2).2 ((humem a).1 ha)
    · rw [List.mem_append, List.mem_cons, humem, hvmem, Finset.mem_erase, Finset.mem_sdiff]
      constructor
      · rintro (h | rfl | ⟨-, h, -⟩)
        · exact (Finset.mem_erase.1 (hDS h)).2
        · exact hz
        · exact h
      · intro hx
        by_cases h1 : x ∈ D
        · exact Or.inl h1
        · by_cases h2 : x = z
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr ⟨h2, hx, h1⟩)
    · rw [List.pairwise_append, List.pairwise_cons]
      refine ⟨hupw, ⟨fun b hb hbz => ?_, hvpw⟩, fun a ha b hb hba => ?_⟩
      · have hbS := (Finset.mem_sdiff.1 (Finset.mem_erase.1 ((hvmem b).1 hb)).2)
        exact hbS.2 (hbelow b hbS.1 hbz)
      · have haD := (humem a).1 ha
        rcases List.mem_cons.1 hb with rfl | hb
        · exact habove a haD hba
        · have hbS := (Finset.mem_sdiff.1 (Finset.mem_erase.1 ((hvmem b).1 hb)).2)
          exact hbS.2 (hdown a haD b hbS.1 hba)

/-- Counting linear extensions by the set of letters placed before `z`. -/
theorem extCount_cut [IsStrictOrder X lt] {S : Finset X} {z : X} (hz : z ∈ S) :
    extCount lt S = ∑ D ∈ cuts lt S z, extCount lt D * extCount lt ((S \ D).erase z) := by
  unfold extCount
  rw [exts_eq_biUnion_cuts hz, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun D hD => ?_
    have hzD : z ∉ D := fun h => (Finset.mem_erase.1 ((mem_cuts.1 hD).1 h)).1 rfl
    rw [Finset.card_image_of_injOn, Finset.card_product]
    rintro ⟨u, v⟩ huv ⟨u', v'⟩ huv' h
    have hzu : z ∉ u := fun h' => hzD ((mem_exts.1 (Finset.mem_product.1 huv).1).2.1 z |>.1 h')
    have hzu' : z ∉ u' := fun h' => hzD ((mem_exts.1 (Finset.mem_product.1 huv').1).2.1 z |>.1 h')
    obtain ⟨rfl, rfl⟩ := append_cons_inj hzu hzu' h
    rfl
  · intro D hD D' hD' hne
    rw [Function.onFun, Finset.disjoint_left]
    intro w hw hw'
    obtain ⟨⟨u, v⟩, huv, rfl⟩ := Finset.mem_image.1 hw
    obtain ⟨⟨u', v'⟩, huv', h⟩ := Finset.mem_image.1 hw'
    have hu := (mem_exts.1 (Finset.mem_product.1 huv).1).2.1
    have hu' := (mem_exts.1 (Finset.mem_product.1 huv').1).2.1
    have hzD : z ∉ D := fun h => (Finset.mem_erase.1 ((mem_cuts.1 hD).1 h)).1 rfl
    have hzD' : z ∉ D' := fun h => (Finset.mem_erase.1 ((mem_cuts.1 hD').1 h)).1 rfl
    obtain ⟨rfl, -⟩ := append_cons_inj (fun h' => hzD' ((hu' z).1 h'))
      (fun h' => hzD ((hu z).1 h')) h
    exact hne (Finset.ext fun x => by rw [← hu, ← hu'])

end Cut

section Map

variable {X Y : Type*} [DecidableEq X] [DecidableEq Y]

omit [DecidableEq X] [DecidableEq Y] in
private theorem exists_map_eq (f : X → Y) :
    ∀ w : List Y, (∀ y ∈ w, ∃ x, f x = y) → ∃ u : List X, u.map f = w
  | [], _ => ⟨[], rfl⟩
  | y :: w, h => by
      obtain ⟨x, rfl⟩ := h y List.mem_cons_self
      obtain ⟨u, rfl⟩ := exists_map_eq f w (fun y hy => h y (List.mem_cons_of_mem _ hy))
      exact ⟨x :: u, rfl⟩

/-- The number of linear extensions depends only on the induced order. -/
theorem extCount_map (ltX : X → X → Prop) (ltY : Y → Y → Prop) (f : X ↪ Y) (S : Finset X)
    (hf : ∀ a ∈ S, ∀ b ∈ S, ltY (f a) (f b) ↔ ltX a b) :
    extCount ltY (S.map f) = extCount ltX S := by
  unfold extCount
  have key : exts ltY (S.map f) = (exts ltX S).image (List.map f) := by
    ext w
    rw [Finset.mem_image, mem_exts]
    constructor
    · rintro ⟨hnd, hmem, hpw⟩
      obtain ⟨u, rfl⟩ := exists_map_eq f w (fun y hy => by
        obtain ⟨x, -, hx⟩ := Finset.mem_map.1 ((hmem y).1 hy)
        exact ⟨x, hx⟩)
      have humem : ∀ x, x ∈ u ↔ x ∈ S := fun x => by
        rw [← Finset.mem_map' f, ← hmem, List.mem_map]
        constructor
        · intro hx
          exact ⟨x, hx, rfl⟩
        · rintro ⟨x', hx', hxx⟩
          exact f.injective hxx ▸ hx'
      refine ⟨u, mem_exts.2 ⟨List.Nodup.of_map f hnd, humem, ?_⟩, rfl⟩
      rw [List.pairwise_map] at hpw
      exact hpw.imp_of_mem fun ha hb h hba =>
        h ((hf _ ((humem _).1 hb) _ ((humem _).1 ha)).2 hba)
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨hnd, hmem, hpw⟩ := mem_exts.1 hu
      refine ⟨hnd.map f.injective, fun y => ?_, ?_⟩
      · rw [List.mem_map, Finset.mem_map]
        constructor
        · rintro ⟨x, hx, rfl⟩
          exact ⟨x, (hmem x).1 hx, rfl⟩
        · rintro ⟨x, hx, rfl⟩
          exact ⟨x, (hmem x).2 hx, rfl⟩
      · rw [List.pairwise_map]
        exact hpw.imp_of_mem fun ha hb h hba =>
          h ((hf _ ((hmem _).1 hb) _ ((hmem _).1 ha)).1 hba)
  rw [key, Finset.card_image_of_injective _ (List.map_injective_iff.2 f.injective)]

end Map

section Stick

variable {X : Type*} [DecidableEq X] {lt : X → X → Prop}

/-- A block of `p - 1` letters interleaved with `a` letters, `p ∤ a`, gives a binomial
divisible by `p` (one carry in base `p`). -/
theorem prime_dvd_choose_stick {p a : ℕ} (hp : p.Prime) (ha : ¬ p ∣ a) :
    p ∣ (p - 1 + a).choose (p - 1) := by
  have hpos := hp.pos
  have hr : 0 < a % p := Nat.pos_of_ne_zero (fun h => ha (Nat.dvd_of_mod_eq_zero h))
  have hrp := Nat.mod_lt a hpos
  apply (hp.dvd_choose_iff (show p - 1 < p by omega) (show p - 1 ≤ p - 1 + a by omega)).mpr
  refine ⟨a % p - 1, by omega, ?_⟩
  have hd := Nat.mod_add_div a p
  have eq : p - 1 + a - (a % p - 1) = p + p * (a / p) := by omega
  rw [eq]
  exact dvd_add (dvd_refl p) (dvd_mul_right p _)

/-- The stick obstruction: a separated block `Q` of `p - 1` letters next to a separated
block `C` whose size is prime to `p` makes the count divisible by `p`. -/
theorem prime_dvd_extCount_of_stick [Std.Irrefl lt] {p : ℕ} (hp : p.Prime) {S Q C : Finset X}
    (hQ : Q ⊆ S) (hC : C ⊆ S \ Q) (hQcard : Q.card = p - 1) (hCcard : ¬ p ∣ C.card)
    (sQ : Separated lt Q (S \ Q)) (sC : Separated lt C ((S \ Q) \ C)) : p ∣ extCount lt S := by
  have hS : S = (Q ∪ C) ∪ ((S \ Q) \ C) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff]
    constructor
    · intro hx
      by_cases h1 : x ∈ Q
      · exact Or.inl (Or.inl h1)
      · by_cases h2 : x ∈ C
        · exact Or.inl (Or.inr h2)
        · exact Or.inr ⟨⟨hx, h1⟩, h2⟩
    · rintro ((h | h) | ⟨⟨h, -⟩, -⟩)
      · exact hQ h
      · exact (Finset.mem_sdiff.1 (hC h)).1
      · exact h
  have hQC : Disjoint Q C := Finset.disjoint_left.2 fun x hx hxC =>
    (Finset.mem_sdiff.1 (hC hxC)).2 hx
  have hdisj : Disjoint (Q ∪ C) ((S \ Q) \ C) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    rw [Finset.mem_sdiff, Finset.mem_sdiff] at hx'
    rcases Finset.mem_union.1 hx with h | h
    · exact hx'.1.2 h
    · exact hx'.2 h
  have hsep : Separated lt (Q ∪ C) ((S \ Q) \ C) :=
    Separated.union_left (sQ.mono le_rfl Finset.sdiff_subset) sC
  have hQsepC : Separated lt Q C := sQ.mono le_rfl hC
  rw [hS, extCount_union_of_separated hdisj hsep, extCount_union_of_separated hQC hQsepC,
    hQcard]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (prime_dvd_choose_stick hp hCcard) _) _) _) _

end Stick

end HasseTreedepth
