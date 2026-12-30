import MathProofs.HasseJump.ExpressionCoreGridLines
import MathProofs.HasseJump.ExpressionCoreGridCount

/-! # A high-rank support in the given presentation

Descending the term itself keeps the witness inside every guide
accepted by that term, including the guide at the true cut ranks.
-/

namespace HasseJump.Clique.Search.Cores.Traces.Grid
open HasseTreedepth Param Finset
open Profiles (target width)
open Exterior (Guided)
open Probe (cutRank)

variable {V K : Type} [DecidableEq V]

/-- A support tested by every guide of this particular term. -/
def Occurs (t : Term V K) (S : Finset V) := ∀ D, Guided D t → D S

theorem balanced (T : Finset V) (many : 2 ≤ T.card)
    (t : Term V K) (big : T.card ≤ 3 * (T ∩ t.verts).card) :
    ∃ S, Occurs t S ∧ T.card ≤ 3 * (T ∩ S).card ∧ 3 * (T ∩ S).card ≤ 2 * T.card := by
  induction t with
  | empty i =>
    simp only [Term.verts,inter_empty,card_empty] at big
    omega
  | leaf x i =>
    refine ⟨_,fun _ g => g.root,big,?_⟩
    have le : (T ∩ {x}).card ≤ ({x} : Finset V).card := card_le_card inter_subset_right
    rw [card_singleton] at le
    rw [Term.verts]
    omega
  | paint _ _ _ ih | link _ _ _ ih => exact ih big
  | fork a b il ir =>
    by_cases stop : 3 * (T ∩ (a.verts ∪ b.verts)).card ≤ 2 * T.card
    · exact ⟨_,fun _ g => g.1,big,stop⟩
    rw [inter_union_distrib_left] at stop
    have le := card_union_le (T ∩ a.verts) (T ∩ b.verts)
    by_cases left : T.card ≤ 3 * (T ∩ a.verts).card
    · obtain ⟨S,m,ok⟩ := il left
      exact ⟨S,fun D g => m D g.2.1,ok⟩
    obtain ⟨S,m,ok⟩ := ir (by omega)
    exact ⟨S,fun D g => m D g.2.2,ok⟩

variable {p : Poset} {d : Bool} {m h j l b s : ℕ} {t : Term (Fin p.code.N) (Fin j)}

def Induced (p : Poset) (m : ℕ) :=
  ∃ f : Fin m × Fin m → Fin p.code.N, Function.Injective f ∧
    ∀ x y, target false p (f x) (f y) ↔ Adj x y

theorem witness (size : m = 6*h) (pos : 0 < h) (grid : Induced p m)
    (pres : t.Presents d (target d p)) :
    ∃ S, Occurs t S ∧ h ≤ cutRank (target false p) S ∧ cutRank (target false p) S ≤ j := by
  obtain ⟨f,inj,adj⟩ := grid
  have count : (cells f).card = m*m := by
    rw [cells,card_image_of_injective _ inj,card_univ,Fintype.card_prod,Fintype.card_fin]
  have many : 2 ≤ (cells f).card := by
    rw [count]
    exact Nat.mul_le_mul (show 2 ≤ m by omega) (show 1 ≤ m by omega)
  have all : cells f ∩ t.verts = cells f := inter_eq_left.mpr fun x _ => pres.2.1 x
  obtain ⟨S,hit,lo,hi⟩ := balanced (cells f) many t (by rw [all]; omega)
  rw [count] at lo hi
  exact ⟨S,hit,rank_bound size f inj adj S lo hi,hit _ (low pres)⟩

theorem lower (size : m = 6*h) (pos : 0 < h) (grid : Induced p m) (d : Bool) :
    h ≤ width d p := by
  obtain ⟨_,pres,_⟩ := (Profiles.original_spec d p).2.2
  obtain ⟨_,_,a,c⟩ := witness size pos grid pres
  exact a.trans c

theorem forced (size : m = 6*h) (pos : 0 < h) (grid : Induced p m)
    (many : b < (p.code.N - l).choose s) (room : l/2+s ≤ h)
    (pres : t.Presents d (target d p)) :
    ∃ S, Occurs t S ∧ h ≤ cutRank (target false p) S ∧ Hard p b l S := by
  obtain ⟨S,hit,a,_⟩ := witness size pos grid pres
  exact ⟨S,hit,a,hard_of_rank many (room.trans a)⟩

end HasseJump.Clique.Search.Cores.Traces.Grid
