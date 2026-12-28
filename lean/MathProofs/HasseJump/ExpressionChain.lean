import MathProofs.HasseJump.ExpressionAssembly

/-! # A three-colour expression for every chain

At each step, colour one marks the last vertex. Add the new vertex
with colour two, link the last vertex to it, retire the old last vertex
to zero and move the new last vertex to one.
-/

namespace HasseJump.Clique.Search.Parts
open HasseTreedepth Param Term
open Profiles (width)

def chain (n : ℕ) : Poset where
  code := ⟨n,fun x y => decide (x.val < y.val)⟩
  isPoset := by
    change IsStrictOrder (Fin n) (fun x y => decide (x.val < y.val) = true)
    exact { irrefl := fun _ h => Nat.lt_irrefl _ (of_decide_eq_true h)
            trans := fun _ _ _ h g => decide_eq_true
              (Nat.lt_trans (of_decide_eq_true h) (of_decide_eq_true g)) }

variable {n : ℕ}

theorem chain_rel (x y : Fin n) : (chain n).code.rel x y ↔ x.val < y.val := by
  change decide (x.val < y.val) = true ↔ _
  rw [decide_eq_true_eq]

theorem chain_edge (x y : Fin n) :
    Covers (chain n).code.rel x y ↔ x.val + 1 = y.val := by
  constructor
  · intro h
    have lt := (chain_rel x y).mp h.1
    by_contra ne
    have zy : x.val+1 < y.val := by omega
    let z : Fin n := ⟨x.val+1,zy.trans y.isLt⟩
    exact h.2 z ((chain_rel x z).mpr (Nat.lt_succ_self _)) ((chain_rel z y).mpr zy)
  · intro e
    refine ⟨(chain_rel x y).mpr (by omega),fun z l r => ?_⟩
    have a := (chain_rel x z).mp l
    have b := (chain_rel z y).mp r
    omega

private theorem segment (b : ℕ) (le : b ≤ n) :
    ∃ t : Term (Fin n) (Fin 3), t.Valid ∧
      (∀ x, x ∈ t.verts ↔ x.val < b) ∧
      (∀ x ∈ t.verts, t.color x = if x.val+1 = b then 1 else 0) ∧
      ∀ x ∈ t.verts, ∀ y ∈ t.verts, t.edge true x y ↔ x.val+1 = y.val := by
  induction b with
  | zero => exact ⟨.empty 0,trivial,by simp [verts],by simp [verts],by simp [verts]⟩
  | succ b ih =>
    obtain ⟨t,ok,mem,col,arc⟩ := ih ((Nat.le_succ _).trans le)
    let z : Fin n := ⟨b,le⟩
    let u := fork t (.leaf z 2)
    have valid : u.Valid := by
      refine ⟨ok,trivial,fun x hx h => ?_⟩
      have eq : x = z := Finset.mem_singleton.mp h
      subst x
      exact Nat.lt_irrefl b ((mem z).mp hx)
    have supp (x) : x ∈ u.verts ↔ x.val < b+1 := by
      rw [show u = fork t (.leaf z 2) from rfl,verts,Finset.mem_union,mem,verts,
        Finset.mem_singleton,← Fin.val_inj]
      change x.val < b ∨ x.val = b ↔ _
      omega
    have ink (x) (hx : x ∈ u.verts) :
        u.color x = if x.val = b then 2 else if x.val+1 = b then 1 else 0 := by
      change (fork t (.leaf z 2)).color x = _
      rw [color]
      by_cases m : x ∈ t.verts
      · rw [if_pos m,col x m,if_neg ((mem x).mp m).ne]
      have a := (supp x).mp hx
      have out := mt (mem x).mpr m
      have same : x.val = b := by omega
      rw [if_neg m,if_pos same] <;> rfl
    refine ⟨paint 2 1 (paint 1 0 (link 1 2 u)),⟨valid,by decide⟩,supp,?_,?_⟩
    · intro x hx
      change recode 2 1 (recode 1 0 (u.color x)) = _
      rw [ink x hx]
      by_cases eq : x.val = b
      · rw [if_pos eq,if_pos (show x.val + 1 = b + 1 by omega)] <;> rfl
      rw [if_neg eq,if_neg (show x.val + 1 ≠ b + 1 by omega)]
      split <;> rfl
    · intro x hx y hy
      change u.edge true x y ∨ rect true 1 2 (u.color x) (u.color y) ↔ _
      have last (a) (ha : a ∈ u.verts) : u.color a = 1 ↔ a.val+1 = b := by
        rw [ink a ha]
        by_cases e : a.val = b
        · rw [if_pos e,e]
          exact iff_of_false (by decide) (by omega)
        rw [if_neg e]
        by_cases hi : a.val+1 = b
        · exact iff_of_true (by rw [if_pos hi]) hi
        exact iff_of_false (by rw [if_neg hi]; decide) hi
      have added (a) (ha : a ∈ u.verts) : u.color a = 2 ↔ a.val = b := by
        rw [ink a ha]
        by_cases e : a.val = b
        · exact iff_of_true (by rw [if_pos e]) e
        rw [if_neg e]
        exact iff_of_false (by split <;> decide) e
      have rect_iff : rect true 1 2 (u.color x) (u.color y) ↔
          x.val+1 = b ∧ y.val = b := by
        simp only [rect,last x hx,added y hy,Bool.true_eq_false,false_and,or_false]
      rw [rect_iff]
      have old : u.edge true x y ↔ x ∈ t.verts ∧ y ∈ t.verts ∧ x.val+1 = y.val := by
        simp only [u,edge,and_false,or_false]
        exact and_congr_right fun a => and_congr_right fun c => arc x a y c
      rw [old,mem,mem]
      have yb := (supp y).mp hy
      omega

theorem chain_width (d : Bool) (n : ℕ) : width d (chain n) ≤ 3 := by
  obtain ⟨t,h,m,_,a⟩ := segment (n := n) n le_rfl
  have full (x) := (m x).mpr x.isLt
  have pres : t.Presents true (Covers (chain n).code.rel) :=
    ⟨h,full,fun x y => (a x (full x) y (full y)).trans (chain_edge x y).symm⟩
  cases d with
  | true => exact ((directed_spec (chain n)).2.1 _).mp ⟨t,pres⟩
  | false =>
    exact (width_comparison (chain n)).1.trans (((directed_spec (chain n)).2.1 _).mp ⟨t,pres⟩)

end HasseJump.Clique.Search.Parts
