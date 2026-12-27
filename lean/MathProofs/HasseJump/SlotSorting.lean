import MathProofs.HasseJump.SlotOrdering
import MathProofs.HasseJump.CountDistinct
import MathProofs.HasseJump.RealizationCost

/-! # Coded sorting for numerical instructions

Use the stable downset partitions of vertex recovery. On supports we
first keep one occurrence of each identifier. On products we keep
every occurrence, including repeated pairs with the same sign.
-/
namespace HasseJump.Clique.Slots.Syntax.Compiler
open HasseTreedepth Param Extrema CountProgram

variable {A : Type} {M : CostModel}

private structure Comparison (c : A → A → Bool) : Prop where
  total : ∀ x y, c x y = true ∨ c y x = true
  trans : ∀ x y z, c x y = true → c y z = true → c x z = true
  antisymm : ∀ x y, c x y = true → c y x = true → x = y

private theorem merge_order {c : A → A → Bool} (h : Comparison c) (xs : List A) :
    (xs.mergeSort c).Pairwise (fun x y => c x y = true) := by
  apply List.pairwise_mergeSort
  · intro x y z a b
    exact h.trans x y z a b
  · intro x y
    simpa only [Bool.or_eq_true] using h.total x y

private theorem same_order {c : A → A → Bool} (h : Comparison c) {xs ys : List A}
    (a : xs.Pairwise (fun x y => c x y = true))
    (b : ys.Pairwise (fun x y => c x y = true)) (p : xs.Perm ys) : xs = ys := by
  apply List.Perm.eq_of_pairwise (le := fun x y => c x y = true) _ a b p
  intro x y _ _ u v
  exact h.antisymm x y u v

private theorem pts_merge [Code A] {c : A → A → Bool} (h : Comparison c)
    (test : PTS M fun q : A × A => c q.1 q.2) :
    PTS M fun xs : List A => xs.mergeSort c := by
  let p := fun a x => c x a
  have call : PTS M fun q : List A × A × A => p q.2.1 q.2.2 :=
    (PTS.snd.snd'.pair PTS.snd.fst').comp test
  refine (Refinement.pts_refine (p := fun _ : List A => p) call
    PTS.ident PTS.ident).of_eq fun xs => ?_
  have perm := Refinement.perm p xs xs
  have m : (xs.mergeSort c).Perm xs := List.mergeSort_perm _ _
  refine same_order h (merge_order h xs) ?_ (m.trans perm.symm)
  have sorted := Refinement.sorted p xs xs (R := fun _ _ => True)
    (List.pairwise_iff_getElem.mpr fun _ _ _ _ _ => trivial)
  refine sorted.imp_of_mem ?_
  intro x y _ hy cmp
  by_contra bad
  have rev : ∀ a, p a x = true → p a y = true :=
    fun a => h.trans y x a ((h.total x y).resolve_left bad)
  have eq := (Refinement.monotone cmp rev).2 y (List.mem_reverse.mpr (perm.mem_iff.mp hy))
  exact bad (eq.trans ((h.total y y).elim id id))

private theorem pts_set [Code A] [DecidableEq A] {key : A → ℕ}
    (inj : Function.Injective key) (cost : PTS M key) :
    PTS M fun xs : List A => xs.toFinset.toList.mergeSort fun x y => decide (key x ≤ key y) := by
  let eq := fun x y => decide (key x = key y)
  let c := fun x y => decide (key x ≤ key y)
  have test : PTS M fun q : A × A => eq q.1 q.2 :=
    PTS.eq' (PTS.fst.comp cost) (PTS.snd.comp cost)
  have dedup : PTS M fun xs : List A => xs.dedup := by
    refine (Distinct.pts_keep eq test).of_eq fun xs => ?_
    have e := Distinct.decode eq id (fun x y => by
      change decide (key x = key y) = true ↔ x = y
      rw [decide_eq_true_eq]
      exact ⟨fun h => inj h,congrArg key⟩) xs
    simpa only [List.map_id] using e.symm
  have h : Comparison c := by
    constructor <;> simp only [c,decide_eq_true_eq]
    · exact fun _ _ => le_total _ _
    · exact fun _ _ _ => le_trans
    · exact fun _ _ a b => inj (le_antisymm a b)
  have cmp : PTS M fun q : A × A => c q.1 q.2 :=
    PTS.le' (PTS.fst.comp cost) (PTS.snd.comp cost)
  refine (dedup.comp (pts_merge h cmp)).of_eq fun xs => ?_
  have p : xs.toFinset.toList.Perm xs.dedup := by
    apply (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (List.nodup_dedup xs)).mpr
    intro x
    rw [Finset.mem_toList,List.mem_toFinset,List.mem_dedup]
  have m (l : List A) : (l.mergeSort c).Perm l := List.mergeSort_perm _ _
  exact same_order h (merge_order h _) (merge_order h _)
    ((m _).trans (p.trans (m _).symm))

theorem pts_listing : PTS M fun xs : List ℕ => listing xs.toFinset :=
  pts_set (A := ℕ) (key := id) (fun _ _ e => e) PTS.ident

theorem pts_pinId : PTS M pinId := by
  have bit : PTS M Bool.toNat :=
    (PTS.cond' PTS.ident (PTS.const 1) (PTS.const 0)).of_eq fun b => by cases b <;> rfl
  have i : PTS M fun x : Pin Colour => x.1.2 := PTS.fst.snd'
  exact (((PTS.const 4).mul i).add
    ((PTS.const 2).mul (PTS.fst.fst'.comp bit))).add (PTS.snd.comp bit)

theorem pts_tokens : PTS M fun xs : List (Pin Colour) => tokens xs.toFinset :=
  pts_set pinId_injective pts_pinId

private def nameLE (i j : ℕ × ℕ) :=
  decide (i.1 < j.1 ∨ i.1 = j.1 ∧ i.2 ≤ j.2)

private theorem name_order : Comparison nameLE := by
  constructor <;> simp only [nameLE,decide_eq_true_eq]
  · intro x y
    omega
  · intro x y z a b
    omega
  · intro x y a b
    exact Prod.ext (by omega) (by omega)

theorem sortedLine_congr {l r : Line} (h : l.Perm r) : sortedLine l = sortedLine r :=
  same_order name_order (merge_order name_order l) (merge_order name_order r)
    ((sortedLine_perm l).trans (h.trans (sortedLine_perm r).symm))

theorem pts_sortedLine : PTS M sortedLine := by
  change PTS M fun xs : Line => xs.mergeSort nameLE
  apply pts_merge name_order
  have x : PTS M fun q : (ℕ × ℕ) × ℕ × ℕ => q.1 := PTS.fst
  have y : PTS M fun q : (ℕ × ℕ) × ℕ × ℕ => q.2 := PTS.snd
  refine ((PTS.lt' x.fst' y.fst').or'
    ((PTS.eq' x.fst' y.fst').and' (PTS.le' x.snd' y.snd'))).of_eq fun q => ?_
  apply Bool.eq_iff_iff.mpr
  simp only [nameLE,decide_eq_true_eq,Bool.or_eq_true,Bool.and_eq_true]

end HasseJump.Clique.Slots.Syntax.Compiler
