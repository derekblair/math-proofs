import MathProofs.HasseJump.ExpressionPendantExact
import MathProofs.HasseJump.ExpressionCoreGridWriter

/-! # Exact discovery on the obstruction family, uniformly in the square

The solver gets just the order. It is not told the side length, which
vertices are cells, the length of the path or the minimum palette.
-/

namespace HasseJump.Clique.Search.Pendant
open HasseTreedepth Param Exterior
open Profiles (target width)
open Cores.Traces
open Cores.Traces.Grid (Tail induced_tail lower linear_palette full_family)
open Parts (ByPalette)

variable {m n : ℕ} {p : Poset}

theorem corner_ray (f : ((Fin m × Fin m) ⊕ Fin n) ≃ Fin p.code.N)
    (adj : ∀ x y, target false p (f x) (f y) ↔ Tail x y) (hm : 3 ≤ m) :
    ∃ q : Ray p n, q.names = fun i => f (.inr i) := by
  let o : Fin m := ⟨0,by omega⟩
  let a := f (.inl (o,o))
  let r (j : ℕ) := if h : 0 < j ∧ j ≤ n then f (.inr ⟨j-1,by omega⟩) else a
  have zero : r 0 = a := by simp [r]
  have step (i : Fin n) : r (i.val+1) = f (.inr i) := by
    unfold r
    rw [dif_pos (show 0 < i.val+1 ∧ i.val+1 ≤ n from ⟨Nat.succ_pos _,i.isLt⟩)]
    exact congrArg f (congrArg Sum.inr (Fin.ext (by simp)))
  have inj (i) (hi : i ≤ n) (j) (hj : j ≤ n) (e : r i = r j) : i = j := by
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j =>
        rw [zero,step ⟨j,hj⟩] at e
        unfold a at e
        cases f.injective e
    | succ i =>
      rw [step ⟨i,hi⟩] at e
      cases j with
      | zero => rw [zero] at e; unfold a at e; cases f.injective e
      | succ j =>
        rw [step ⟨j,hj⟩] at e
        exact congrArg Nat.succ (congrArg Fin.val (Sum.inr.inj (f.injective e)))
  refine ⟨⟨r,inj,?_⟩,funext step⟩
  intro i hi x
  rw [step ⟨i,hi⟩]
  obtain ⟨z,rfl⟩ := f.surjective x
  rw [adj]
  constructor
  · cases z with
    | inl b =>
      rintro ⟨u,v,e⟩
      change i = 0 at e
      rw [e,zero]
      exact .inl (congrArg f (congrArg Sum.inl (Prod.ext (Fin.ext u) (Fin.ext v))))
    | inr j =>
      rintro (e|e)
      · change i+1 = j.val at e
        exact .inr ⟨by omega,by rw [show i+2 = j.val+1 by omega,step]⟩
      · change j.val+1 = i at e
        exact .inl (by rw [← e,step])
  rintro (e|⟨lt,e⟩)
  · cases i with
    | zero =>
      rw [zero] at e
      unfold a at e
      obtain rfl := f.injective e
      exact ⟨rfl,rfl,rfl⟩
    | succ j =>
      rw [step ⟨j,by omega⟩] at e
      have hz := f.injective e
      cases z with
      | inl b => simp at hz
      | inr k =>
        rw [Sum.inr.inj hz]
        exact Or.inr rfl
  rw [step ⟨i+1,lt⟩] at e
  obtain rfl := f.injective e
  exact .inl rfl

def Corners (p : Poset) :=
  ∃ h ≥ 3, ∃ n : ℕ, ∃ f : ((Fin (6*h) × Fin (6*h)) ⊕ Fin n) ≃ Fin p.code.N,
    ∀ x y, target false p (f x) (f y) ↔ Tail x y

theorem corner_core (d : Bool) (fam : Corners p) : ShortCore d p := by
  obtain ⟨h,high,n,f,adj⟩ := fam
  have lo := lower (h := h) rfl (by omega) (induced_tail (p := p) f adj) d
  obtain ⟨q,eq⟩ := corner_ray (p := p) f adj (by omega)
  refine ⟨n,q,high.trans lo,by rw [eq]; exact peel (p := p) f adj (by omega),?_⟩
  have size := Fintype.card_congr f
  simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin] at size
  rw [← size,show 6*h*(6*h) = 36*h^2 by ring]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left lo _)) _

theorem grid_exact (M : CostModel) (d : Bool) :
    Tapes M d Corners id ∧ Orders M d Corners id := by
  have hit : Tapes M d Corners id := by
    apply tapes
    intro p fam
    obtain ⟨_,q,room,pref,small⟩ := corner_core d fam
    exact q.promise d room pref small
  exact ⟨hit,hit.orders⟩

theorem no_directory (d : Bool) :
    ¬ ∃ t, treeModel.Runs (optimalList d) t ∧ ByPalette d Corners t := by
  rw [writer_iff]
  rintro ⟨g,j,bound⟩
  let h := j+3
  let m := 6*h
  let c := Param.sup g (m+2)
  let n := Grid.cutoff c j 0
  have high : 3 ≤ h := by unfold h; omega
  obtain ⟨p,f,adj,_,_,_,_,_,size⟩ := full_family m n (by unfold m; omega)
  have lo := lower (h := h) rfl (by omega) (induced_tail (p := p) f adj) d
  have hi : width d p ≤ m+2 := by
    simpa only [max_eq_right (show 1 ≤ m by unfold m; omega)] using linear_palette (p := p) f adj d
  have big : Grid.cutoff c j 0 ≤ p.code.N := by rw [size]; exact Nat.le_add_left _ _
  have many := Grid.choose_large big
  rw [Nat.sub_zero] at many
  have more := many.trans_le
    (Grid.mass_large (p := p) (s := j+1) (width d p) (by unfold h at lo; omega))
  exact more.not_ge ((bound p ⟨h,high,n,f,adj⟩).trans
    (Nat.mul_le_mul_right _ (Param.le_sup g hi)))

end HasseJump.Clique.Search.Pendant
