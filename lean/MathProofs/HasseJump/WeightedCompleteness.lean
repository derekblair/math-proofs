import MathProofs.HasseJump.WeightedSheet

/-! # Every winning word survives at every node

The auxiliary debit is a proof variable. The ledger checks only the
local toll. At a tight union with zero debit both children are tight
and both child debits vanish.
-/

namespace HasseJump.Clique.Verifier.Weighted.Ties
open Finset
open SignedDecisions (clip)

variable {V K : Type}

private theorem put_pair {A B : Type} {s : Sheet A} {u : Sheet B}
    {x : List Bool × A} {y : List Bool × B} (hx : x ∈ s) (hy : y ∈ u) :
    Block.pack (x,y) ∈ Block.concat s u := by
  classical
  rw [Block.concat]
  exact mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,rfl⟩

variable [DecidableEq V] [DecidableEq K] [Fintype K]
  {ks : List K} {t : Term V K} {bits : List Bool} {X : Type} {f : X → V} {s : Script K X}

private theorem put_panel (ks : List K) (p : Panel K) : (cells ks p,p) ∈ Counter.panels ks := by
  letI : DecidableEq (Panel K) := Classical.typeDecidableEq _
  rw [Counter.panels,Counter.choices]
  exact mem_image.mpr ⟨p,mem_univ _,rfl⟩

theorem survives (xs : List V) (w : V × V → ℤ) (parse : Spells ks t bits X f s) :
    ∃ z d, Charges xs w t X f s z d ∧
      (z ∈ table xs (clip w) t → d = 0 → (bits,some z) ∈ sheet xs ks w t) := by
  letI : DecidableEq (Cell V K) := Classical.typeDecidableEq _
  induction parse with
  | empty i =>
    refine ⟨start V K,0,⟨.empty i,.empty i⟩,fun _ _ => ?_⟩
    rw [sheet,Counter.choices]
    exact mem_image.mpr ⟨(),mem_univ _,rfl⟩
  | leaf v i a b =>
    refine ⟨single xs v i a b,0,⟨.leaf v i a b,.leaf v i a b⟩,fun _ _ => ?_⟩
    rw [sheet,Counter.choices]
    exact mem_image.mpr ⟨(a,b),mem_univ _,rfl⟩
  | @paint t _ _ _ _ i j _ ih =>
    obtain ⟨a,d,h,put⟩ := ih
    refine ⟨paintRow xs i j t a,d,⟨.paint i j h.gain,.paint i j h.loss⟩,?_⟩
    intro m zero
    have child := h.gain.unary_child (.paint i j t) (Term.recode i j) (fun _ _ => false) m
    rw [sheet,Block.relabel]
    refine mem_image.mpr ⟨_,put child zero,?_⟩
    simp only [advance,if_pos m]
  | @link t _ _ _ _ i j _ ih =>
    obtain ⟨a,d,h,put⟩ := ih
    refine ⟨linkRow xs i j t a,d,⟨.link i j h.gain,.link i j h.loss⟩,?_⟩
    intro m zero
    have child := h.gain.unary_child (.link i j t) id (fun x y => decide (x = i ∧ y = j)) m
    rw [sheet,Block.relabel]
    refine mem_image.mpr ⟨_,put child zero,?_⟩
    simp only [advance,if_pos m]
  | @fork l r _ _ _ _ _ _ _ _ p q _ _ il ir =>
    obtain ⟨a,d,ha,pa⟩ := il
    obtain ⟨b,e,hb,pb⟩ := ir
    let loss := toll (debit w) l r a.1.2 b.1.2 p q
    refine ⟨joinRow xs (clip w) l r a b p q,d+e+loss,
      ⟨.fork p q ha.gain hb.gain,.fork p q ha.loss hb.loss⟩,?_⟩
    intro m zero
    obtain ⟨ma,mb⟩ := ha.gain.fork_children hb.gain p q m
    have children := put_pair (pa ma (by omega)) (pb mb (by omega))
    have panels := put_pair (put_panel ks p) (put_panel ks q)
    rw [sheet,Block.relabel]
    refine mem_image.mpr ⟨_,put_pair children panels,?_⟩
    have clear : toll (debit w) l r a.1.2 b.1.2 p q = 0 := by
      change loss = 0
      omega
    simp only [Block.pack,merge,if_pos (And.intro m clear)]

end HasseJump.Clique.Verifier.Weighted.Ties
