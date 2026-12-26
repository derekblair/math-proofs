import MathProofs.HasseJump.SlotLeaves
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Ring

/-! # Evaluating the generating function after attaching private leaves

Fix the old selection and group the possible new arcs by their owner's
slot. Each free slot contributes one empty choice and one choice of
degree one per leaf. An occupied slot has only the empty choice.
-/

namespace HasseJump.Clique.Slots
open Finset
open scoped Classical

noncomputable def value {U : Type} [Fintype U] [DecidableEq U] (C : U → U → Bool) (z : ℚ) :=
  ∑ T ∈ univ.filter (fun T => Feasible C T), z ^ cardRel T

variable {V W : Type} [Fintype W]

private noncomputable def choices (owner : W → V × Bool) (A : Finset (V × Bool)) :
    Finset (Finset W) :=
  (univ : Finset W).powerset.filter fun (L : Finset W) =>
    (∀ w ∈ L, owner w ∈ A) ∧ Set.InjOn owner (↑L : Set W)

variable {owner : W → V × Bool} {A : Finset (V × Bool)} {q : V × Bool} {L : Finset W}

private theorem mem_choices :
    L ∈ choices owner A ↔ (∀ w ∈ L, owner w ∈ A) ∧ Set.InjOn owner (↑L : Set W) := by
  rw [choices,mem_filter]
  exact and_iff_right (mem_powerset.mpr (subset_univ _))

variable [DecidableEq V]

def multiplicity (owner : W → V × Bool) (q : V × Bool) :=
  (univ.filter fun w => owner w = q).card

private theorem add_leaf [DecidableEq W] (fresh : q ∉ A) (h : L ∈ choices owner A)
    {w : W} (e : owner w = q) :
    insert w L ∈ choices owner (insert q A) := by
  obtain ⟨into,inj⟩ := mem_choices.mp h
  refine mem_choices.mpr ⟨?_,?_⟩
  · intro a ha
    rcases mem_insert.mp ha with rfl | k
    · exact mem_insert.mpr (.inl e)
    · exact mem_insert_of_mem (into a k)
  · intro a ha b hb eq
    rcases mem_insert.mp ha with x | x <;> rcases mem_insert.mp hb with y | y
    · exact x.trans y.symm
    · have g : owner b = q := eq.symm.trans ((congrArg owner x).trans e)
      exact (fresh (g ▸ into b y)).elim
    · have g : owner a = q := eq.trans ((congrArg owner y).trans e)
      exact (fresh (g ▸ into a x)).elim
    · exact @inj a x b y eq

private theorem drop_leaf [DecidableEq W] (h : L ∈ choices owner (insert q A))
    {w : W} (hw : w ∈ L) (e : owner w = q) :
    L.erase w ∈ choices owner A := by
  obtain ⟨into,inj⟩ := mem_choices.mp h
  refine mem_choices.mpr ⟨?_,?_⟩
  · intro a ha
    obtain ⟨ne,k⟩ := mem_erase.mp ha
    exact (mem_insert.mp (into a k)).resolve_left
      (fun eq => ne (@inj a k w hw (eq.trans e.symm)))
  · intro a ha b hb eq
    exact @inj a (mem_of_mem_erase ha) b (mem_of_mem_erase hb) eq

private theorem split_choices (owner : W → V × Bool) (fresh : q ∉ A) (z : ℚ) :
    (∑ L ∈ choices owner (insert q A), z ^ L.card) =
      (1 + (multiplicity owner q : ℚ) * z) * ∑ L ∈ choices owner A, z ^ L.card := by
  let hit (L : Finset W) := ∃ w ∈ L, owner w = q
  let D := univ.filter fun w => owner w = q
  have absent {w : W} {B : Finset W} (hw : w ∈ D) (h : B ∈ choices owner A) :
      w ∉ B := by
    intro m
    exact fresh ((mem_filter.mp hw).2 ▸ (mem_choices.mp h).1 w m)
  have skip : (choices owner (insert q A)).filter (fun L => ¬ hit L) = choices owner A := by
    ext B
    rw [mem_filter,mem_choices,mem_choices]
    constructor
    · rintro ⟨⟨into,inj⟩,no⟩
      exact ⟨fun w hw => (mem_insert.mp (into w hw)).resolve_left
        (fun e => no ⟨w,hw,e⟩),inj⟩
    · rintro ⟨into,inj⟩
      refine ⟨⟨fun w hw => mem_insert_of_mem (into w hw),inj⟩,?_⟩
      rintro ⟨w,hw,e⟩
      exact fresh (e ▸ into w hw)
  have used_sum : (∑ p ∈ D ×ˢ choices owner A, z ^ p.2.card * z) =
      ∑ L ∈ (choices owner (insert q A)).filter hit, z ^ L.card := by
    refine sum_bij (fun p _ => insert p.1 p.2) ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨hw,hL⟩ := mem_product.mp hp
      have e := (mem_filter.mp hw).2
      exact mem_filter.mpr ⟨add_leaf fresh hL e,p.1,mem_insert_self _ _,e⟩
    · rintro ⟨w,B⟩ hw ⟨u,F⟩ hu eq
      change insert w B = insert u F at eq
      obtain ⟨wd,hB⟩ := mem_product.mp hw
      obtain ⟨_,hF⟩ := mem_product.mp hu
      have m : w ∈ insert u F := eq ▸ mem_insert_self w B
      have wu : w = u := (mem_insert.mp m).resolve_right (absent wd hF)
      subst u
      have same : (insert w B).erase w = (insert w F).erase w :=
        congrArg (fun s : Finset W => s.erase w) eq
      rw [erase_insert (absent wd hB),erase_insert (absent wd hF)] at same
      exact Prod.ext rfl same
    · intro B hB
      obtain ⟨h,w,hw,e⟩ := mem_filter.mp hB
      exact ⟨(w,B.erase w),mem_product.mpr
        ⟨mem_filter.mpr ⟨mem_univ _,e⟩,drop_leaf h hw e⟩,insert_erase hw⟩
    · intro p hp
      obtain ⟨hw,hL⟩ := mem_product.mp hp
      change z ^ p.2.card * z = z ^ (insert p.1 p.2).card
      rw [card_insert_of_notMem (absent hw hL),pow_succ]
  rw [← sum_filter_add_sum_filter_not _ hit,skip,← used_sum,sum_product]
  change (∑ _w ∈ D, ∑ B ∈ choices owner A, z ^ B.card * z) +
    (∑ B ∈ choices owner A, z ^ B.card) = _
  rw [sum_const,nsmul_eq_mul,← sum_mul]
  change (multiplicity owner q : ℚ) * ((∑ L ∈ choices owner A, z ^ L.card) * z) +
    (∑ L ∈ choices owner A, z ^ L.card) = _
  ring

private theorem choices_product (owner : W → V × Bool) (z : ℚ) (A : Finset (V × Bool)) :
    (∑ L ∈ choices owner A, z ^ L.card) =
      ∏ q ∈ A, (1 + (multiplicity owner q : ℚ) * z) := by
  induction A using Finset.induction_on with
  | empty =>
    have init : choices owner ∅ = {∅} := by
      ext L
      rw [mem_choices,mem_singleton]
      constructor
      · rintro ⟨into,_⟩
        exact eq_empty_of_forall_notMem fun w h => notMem_empty _ (into w h)
      · rintro rfl
        simp [Set.InjOn]
    simp [init]
  | @insert q A fresh ih =>
    rw [split_choices owner fresh,prod_insert fresh,ih]

variable [DecidableEq W] [Fintype V]

private def mask (L : Finset W) (w : W) := decide (w ∈ L)

private theorem marked (L : Finset W) :
    (univ.filter fun w => mask L w = true) = L := by
  ext w
  simp [mask]

private theorem read_mask (J : W → Bool) :
    mask (univ.filter fun w => J w = true) = J := by
  funext w
  apply Bool.eq_iff_iff.mpr
  simp [mask]

private theorem feasible_mask {C S : V → V → Bool} (ok : Feasible C S)
    (owner : W → V × Bool) (L : Finset W) :
    Feasible (attach owner C (fun _ => true)) (attach owner S (mask L)) ↔
      L ∈ choices owner (univ.filter fun q => Free S q) := by
  have eq : {w | mask L w = true} = (↑L : Set W) := by
    ext w
    simp [mask]
  rw [feasible_attach,mem_choices,and_iff_right ok,eq]
  simp only [mask,decide_eq_true_eq,mem_filter,mem_univ,true_and]

/-- Evaluate a private-leaf instance by giving each free slot its own
linear factor. There are no restrictions on the sign or size of z. -/
theorem product_value (C : V → V → Bool) (owner : W → V × Bool) (z : ℚ) :
    value (attach owner C (fun _ => true)) z =
      ∑ S ∈ univ.filter (fun S => Feasible C S), z ^ cardRel S *
        ∏ q ∈ (univ.filter fun q => Free S q), (1 + (multiplicity owner q : ℚ) * z) := by
  have maps : ∀ T ∈ univ.filter (fun T => Feasible (attach owner C (fun _ => true)) T),
      old T ∈ univ.filter (fun S => Feasible C S) := by
    intro T hT
    have h := (mem_filter.mp hT).2
    have a : Feasible (attach owner C (fun _ => true))
        (attach owner (old T) (chosen owner T)) := by rw [reassemble h]; exact h
    exact mem_filter.mpr ⟨mem_univ _,(feasible_attach.mp a).1⟩
  rw [value,← sum_fiberwise_of_maps_to maps]
  refine sum_congr rfl fun S hS => ?_
  have ok : Feasible C S := (mem_filter.mp hS).2
  rw [← choices_product owner z,mul_sum]
  symm
  refine sum_bij (fun L _ => attach owner S (mask L)) ?_ ?_ ?_ ?_
  · intro L hL
    exact mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_univ _,(feasible_mask ok owner L).mpr hL⟩,old_attach owner S (mask L)⟩
  · intro L _ B _ e
    change attach owner S (mask L) = attach owner S (mask B) at e
    have eq := congrArg (chosen owner) e
    rw [chosen_attach,chosen_attach] at eq
    rw [← marked L,eq,marked]
  · intro T hT
    obtain ⟨h,e⟩ := mem_filter.mp hT
    have h' := (mem_filter.mp h).2
    let L := univ.filter fun w => chosen owner T w = true
    have eq : attach owner S (mask L) = T := by
      unfold L
      rw [read_mask,← e]
      exact reassemble h'
    exact ⟨L,(feasible_mask ok owner L).mp (by rw [eq]; exact h'),eq⟩
  · intro L _
    change z ^ cardRel S * z ^ L.card = z ^ cardRel (attach owner S (mask L))
    rw [card_attach,marked,pow_add]

end HasseJump.Clique.Slots
