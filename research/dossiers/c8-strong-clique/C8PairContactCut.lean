import C8TwoOutsideCycle

namespace C8Skeleton.ContactMask

open Finset
variable {k : ℕ} {V : Type*} {G : SimpleGraph V}

/-- Computable ordered list with exactly the members of the contact mask. -/
def maskList (s : Finset (Fin (2*k))) : List (Fin (2*k)) :=
  (List.finRange (2*k)).filter (fun i => decide (i ∈ s))

theorem mem_maskList (s : Finset (Fin (2*k))) (i : Fin (2*k)) :
    i ∈ maskList s ↔ i ∈ s := by
  simp [maskList]

/-- A checked cycle on two contact masks rules out those two distinct actual
exterior vertices even when there is no edge between them. -/
theorem pair_contact_cut [DecidableRel G.Adj]
    {g : Graph} (len : g.length = 2*k)
    (high : ∀ i : Fin (2*k), adj g i.val (2*k) = false ∧ adj g i.val (2*k+1) = false)
    (c : Fin (2*k) ↪ V) {x y : V}
    (offx : ∀ i, x ≠ c i) (offy : ∀ i, y ≠ c i)
    (amb : ∀ i j : Fin (2*k), adj g i.val j.val = true ↔ G.Adj (c i) (c j))
    (free : ¬ ∃ z : V, ∃ p : G.Walk z z, p.IsCycle ∧ p.length = 8)
    (s t : Finset (Fin (2*k))) (eqx : contacts G c x = s) (eqy : contacts G c y = t)
    (w : Nat)
    (checked : cycleWitness (twoOutsideGraph g (maskList s) (maskList t) false) w = true) :
    x = y := by
  by_contra xy
  have sx : ∀ i ∈ maskList s, G.Adj x (c i) := by
    intro i hi
    have hh := (mem_maskList s i).1 hi
    rw [← eqx] at hh
    exact ((mem_contacts c x i).1 hh).symm
  have sy : ∀ i ∈ maskList t, G.Adj y (c i) := by
    intro i hi
    have hh := (mem_maskList t i).1 hi
    rw [← eqy] at hh
    exact ((mem_contacts c y i).1 hh).symm
  have f := two_outside_no_cycle len high c x y xy offx offy amb
    (maskList s) (maskList t) sx sy false (by intro h; contradiction) free w
  rw [checked] at f
  contradiction

#print axioms pair_contact_cut
end C8Skeleton.ContactMask
