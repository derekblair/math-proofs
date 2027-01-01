import MathProofs.HasseJump.AnnotationMatrix

/-! # Inverse indices on matrices, for every size and for signed winners -/

namespace HasseJump.Clique.Verifier.Routes
open HasseTreedepth Param
open Binary (Word value)
open Sparse.Circuit (Packet index)
open SignedDecisions (winners mem_winners Selection)

def RoundTrips (p : Poset) (q : Packet) (j : ℕ) (u : Input)
    (s : Finset (Selection (Fin p.code.N))) : Prop :=
  let rel := Slots.Machine.relation p.code.N
  (∀ b : Word, rel b ∈ s →
    let i := rank (q,j,u,b)
    value i < s.card ∧ rel (seek (q,j,u,p.code,i)).1 = rel b) ∧
  ∀ i : Word, value i < s.card →
    let out := seek (q,j,u,p.code,i)
    rel out.1 ∈ s ∧ value (rank (q,j,u,out.1)) = value i ∧
      ∃ w ∈ exts p.code.rel Finset.univ, out.2 = w.map Fin.val ∧
        ∀ x y, rel out.1 x y = true → selOf p.code.rel (posUnder w) x y = true

variable {k : ℕ} {p : Poset} {ks : List (Fin k)} {t : Term (Fin p.code.N) (Fin k)}
  {D : Fin p.code.N → Fin p.code.N → Prop}

theorem lift_inverse (term : t.Presents true D) (q : Packet) (j : ℕ)
    (s : Finset (Selection (Fin p.code.N))) (valid : ∀ S ∈ s, Feasible (coversB p.code.rel) S)
    (inv :
      (∀ S ∈ s, value (index q j false (answers ks t S)).2 < s.card ∧
        (index q j true (index q j false (answers ks t S)).2).1 = answers ks t S) ∧
      ∀ i, value i < s.card → ∃ S ∈ s,
        value (index q j false (answers ks t S)).2 = value i ∧
        (index q j true i).1 = answers ks t S) :
    RoundTrips p q j (input ks t) s := by
  dsimp only [RoundTrips]
  constructor
  · intro b hb
    obtain ⟨bound,word⟩ := inv.1 _ hb
    rw [rank_eq term.1 term.2.1]
    exact ⟨bound,(seek_eq (p := p) term.1 term.2.1 (valid _ hb) word).1⟩
  · intro i hi
    obtain ⟨S,m,back,word⟩ := inv.2 i hi
    obtain ⟨eq,real⟩ := seek_eq (p := p) term.1 term.2.1 (valid S m) word
    rw [rank_eq term.1 term.2.1,eq]
    exact ⟨m,back,real⟩

theorem sizes (colors : ∀ c, c ∈ ks) (term : t.Presents true D)
    (reach : ∀ x y, p.code.rel x y ↔ Relation.TransGen D x y) (j : ℕ) :
    RoundTrips p (Sparse.Circuit.prepare ks t) j (input ks t)
      (Counter.family ks t p.code.rel [] j) := by
  classical
  have : IsStrictOrder _ p.code.rel := p.isPoset
  exact lift_inverse (p := p) (ks := ks) term (Sparse.Circuit.prepare ks t) j
    (Counter.family ks t p.code.rel [] j) (fun _ h => (Finset.mem_filter.mp h).2.1)
    (Sparse.Circuit.inverse term reach colors j)

theorem signed {xs : List (Fin p.code.N)} (all : ∀ x, x ∈ xs)
    (colors : ∀ c, c ∈ ks) (term : t.Presents true D)
    (reach : ∀ x y, p.code.rel x y ↔ Relation.TransGen D x y)
    (w : Fin p.code.N × Fin p.code.N → ℤ) :
    RoundTrips p (Weighted.Ties.prepare xs ks w t) 0 (input ks t) (winners w p.code.rel) := by
  have : IsStrictOrder _ p.code.rel := p.isPoset
  exact lift_inverse (p := p) (ks := ks) term (Weighted.Ties.prepare xs ks w t) 0
    (winners w p.code.rel) (fun _ h => ((mem_winners w p.code.rel _).mp h).1)
    (Weighted.Ties.inverse all colors term reach w)

end HasseJump.Clique.Verifier.Routes
