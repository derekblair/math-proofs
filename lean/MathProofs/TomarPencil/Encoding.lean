import MathProofs.TomarPencil.Sieve

/-! A census can be verified on abstract boards, without an ambient plane.
The geometric argument below transports a cover certificate to actual lines. -/
namespace TomarPencil
open Finset
variable {P L : Type*} [DecidableEq P] [DecidableEq L]

namespace Board
variable {B : Board P L}

def Cover.containsPair {i : Fin 4} (C : B.Cover i) (t : L × L) : Prop :=
  t.1 ≠ t.2 ∧ ∃ x ∈ C.rows, ∃ p q, C.pick x p t.1 ∧ C.pick x q t.2

/-- Each list covers *every* solution of that direction's projected problem.
A mask may omit bits, but every bit it retains must be supported. -/
inductive Encodes (B : Board P L) (key : ℕ → L × L) : List (List ℕ) → List (Fin 4) → Prop
  | nil : Encodes B key [] []
  | cons {i : Fin 4} {is : List (Fin 4)} {r : List ℕ} {rs : List (List ℕ)} :
    i ∉ is → (∀ C : B.Cover i, ∃ m ∈ r, ∀ k, m.testBit k = true → C.containsPair (key k)) →
    Encodes B key rs is → Encodes B key (r :: rs) (i :: is)

end Board

/-- Pure census obligation. No incidence axioms, pencil or compatibility test
occur in this statement. The order of the four directions may vary by chart. -/
def Enumerated (P L : Type*) [DecidableEq P] [DecidableEq L] (tables : List Entry) : Prop :=
  ∀ B : Board P L, B.Sieved → ∃ e ∈ tables, ∃ key dirs, B.Encodes key e.choices dirs

namespace Pencil
variable {A : Arc P L} (D : Pencil A)

theorem transport {key : ℕ → L × L} {rs : List (List ℕ)} {dirs : List (Fin 4)}
    (h : D.board.Encodes key rs dirs) : ∃ ds, D.Realizes key rs ds := by
  choose f hf using D.singleton_exists
  have inj : Function.Injective f := by
    intro i j e
    exact singleton_injective (((hf i).2.symm.trans (congrArg D.mark e)).trans (hf j).2)
  refine ⟨dirs.map f,?_⟩
  induction h with
  | nil => exact .nil
  | @cons i is r rs hn ha _ ih =>
    obtain ⟨hd,hm⟩ := hf i
    obtain ⟨m,ht,w⟩ := ha (D.projection hd hm)
    refine .cons (D.single_radial hd hm) ?_ ht ?_ ih
    · intro h
      obtain ⟨j,hj,e⟩ := List.mem_map.mp h
      exact hn (inj e ▸ hj)
    intro k hk
    obtain ⟨ne,x,hx,p,q,a,b⟩ := w k hk
    obtain ⟨hl,hk⟩ := mem_sdiff.mp (show x ∈ A.pts (f i) \ A.K from hx)
    exact ⟨x,hk,A.mem_pencil.mpr ⟨(A.mem_pencil.mp hd).1,hl⟩,D.cell_in_row a,D.cell_in_row b,ne⟩

theorem located_of_enumerated {tables : List Entry} (h : Enumerated P L tables)
    (hn : ¬ D.Concentrated) : D.Located tables := by
  obtain ⟨e,he,key,dirs,t⟩ := h D.board (D.sieved hn)
  exact ⟨e,he,key,D.transport t⟩

end Pencil
end TomarPencil
