import MathProofs.HasseJump.CliqueTerm
import Mathlib.Logic.Equiv.Fintype

/-! # Outside neighbourhoods on a binary partition

The first budget bounds the number of distinct pairs of rows at one
cut. The second bounds the sum at siblings. A term need not respect
disjoint child palettes, so its two budgets can differ by a factor two.
-/

namespace HasseJump.Clique.Search.Cuts
open Finset Term

variable {V : Type} [DecidableEq V] [Fintype V]
  (G : V → V → Prop) [DecidableRel G]

def row (S : Finset V) (x : V) : Finset V × Finset V :=
  ((univ \ S).filter (G x), (univ \ S).filter fun z => G z x)

def load (S : Finset V) := (S.image (row G S)).card

theorem same {S : Finset V} {x y : V} : row G S x = row G S y ↔
    ∀ z ∉ S, (G x z ↔ G y z) ∧ (G z x ↔ G z y) := by
  constructor
  · intro e z hz
    have a := congrArg (fun p : Finset V × Finset V => z ∈ p.1) e
    have b := congrArg (fun p : Finset V × Finset V => z ∈ p.2) e
    simpa [row,hz] using And.intro (Iff.of_eq a) (Iff.of_eq b)
  · intro h
    apply Prod.ext <;> ext z <;> by_cases hz : z ∈ S
    · simp [row,hz]
    · simp [row,hz,(h z hz).1]
    · simp [row,hz]
    · simp [row,hz,(h z hz).2]

theorem forget {A B : Finset V} (sub : A ⊆ B) {x y : V}
    (eq : row G A x = row G A y) : row G B x = row G B y :=
  (same G).mpr fun z hz => (same G).mp eq z (fun m => hz (sub m))

theorem load_le (S : Finset V) : load G S ≤ S.card := card_image_le

/-- A plan has no unary steps and no empty child at a split. -/
inductive Plan (k b : ℕ) : Finset V → Prop where
  | base {S : Finset V} (small : S.card ≤ 1) (fits : load G S ≤ k) : Plan k b S
  | split {A B : Finset V} (left : Plan k b A) (right : Plan k b B) (a : A.Nonempty)
      (c : B.Nonempty) (sep : Disjoint A B) (fits : load G (A ∪ B) ≤ k)
      (joint : load G A + load G B ≤ b) : Plan k b (A ∪ B)

variable {G} {k b : ℕ} {S : Finset V}

theorem Plan.bound (p : Plan G k b S) : load G S ≤ k := by
  cases p with
  | base _ h => exact h
  | split _ _ _ _ _ h _ => exact h

theorem Plan.mono {j c : ℕ} (p : Plan G k b S) (h : k ≤ j) (g : b ≤ c) :
    Plan G j c S := by
  induction p with
  | base s f => exact .base s (f.trans h)
  | split _ _ a d sep f joint l r => exact .split l r a d sep (f.trans h) (joint.trans g)

theorem occupied {K : Type} [DecidableEq K] {t : Term V K} (h : t.Twins G) :
    load G t.verts ≤ (t.verts.image t.color).card := by
  classical
  let pick (i : K) : Finset V × Finset V :=
    if e : ∃ x ∈ t.verts, t.color x = i then row G t.verts e.choose else (∅,∅)
  apply card_le_card_of_surjOn pick
  intro r hr
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hr
  refine ⟨t.color x,mem_image_of_mem _ hx,?_⟩
  have e : ∃ y ∈ t.verts, t.color y = t.color x := ⟨x,hx,rfl⟩
  dsimp only [pick]
  rw [dite_eq_left e]
  exact (same G).mpr (h _ e.choose_spec.1 _ hx e.choose_spec.2)

theorem twins_bound {t : Term V (Fin k)} (h : t.Twins G) : load G t.verts ≤ k := by
  exact (occupied h).trans ((card_le_univ _).trans_eq (Fintype.card_fin _))

theorem of_context {d : Bool} {t : Term V (Fin k)} (h : t.Context d G) :
    Plan G k (k+k) t.verts := by
  induction t with
  | empty i => exact .base (by simp [verts]) (twins_bound h.outside)
  | leaf x i => exact .base (by simp [verts]) (twins_bound h.outside)
  | paint i j t ih => exact ih h.paint
  | link i j t ih => exact ih h.link
  | fork l r il ir =>
    have a := il h.left
    have c := ir h.right
    rw [verts]
    rcases eq_empty_or_nonempty l.verts with e | u
    · rw [e,empty_union]
      exact c
    rcases eq_empty_or_nonempty r.verts with e | v
    · rw [e,union_empty]
      exact a
    have fits := twins_bound h.outside
    rw [verts] at fits
    exact .split a c u v (disjoint_left.mpr fun x hx => h.valid.2.2 x hx) fits
      (Nat.add_le_add a.bound c.bound)

theorem necessary {d : Bool} {t : Term V (Fin k)} (h : t.Presents d G) :
    Plan G k (k+k) univ := by
  have e : t.verts = univ := eq_univ_of_forall h.2.1
  rw [← e]
  exact of_context h.context

end HasseJump.Clique.Search.Cuts
