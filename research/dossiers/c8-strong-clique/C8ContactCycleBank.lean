import C8PairContactCut

namespace C8Skeleton.ContactMask

variable {k : ℕ} {V : Type*} {G : SimpleGraph V}

structure PairCut (k : Nat) where
  left : Finset (Fin (2*k))
  right : Finset (Fin (2*k))
  cycle : Nat

def PairCut.check (g : Graph) (s t : Finset (Fin (2*k))) (p : PairCut k) : Bool :=
  decide (p.left = s) && decide (p.right = t) &&
    cycleWitness (twoOutsideGraph g (maskList s) (maskList t) false) p.cycle

def pairBankCheck (g : Graph) (cuts : List (PairCut k))
    (s t : Finset (Fin (2*k))) : Bool :=
  cuts.any (PairCut.check g s t)

theorem pair_bank_cut [DecidableRel G.Adj]
    {g : Graph} (len : g.length = 2*k)
    (high : ∀ i : Fin (2*k), adj g i.val (2*k) = false ∧ adj g i.val (2*k+1) = false)
    (c : Fin (2*k) ↪ V) {x y : V}
    (offx : ∀ i, x ≠ c i) (offy : ∀ i, y ≠ c i)
    (amb : ∀ i j : Fin (2*k), adj g i.val j.val = true ↔ G.Adj (c i) (c j))
    (free : ¬ ∃ z : V, ∃ p : G.Walk z z, p.IsCycle ∧ p.length = 8)
    (cuts : List (PairCut k))
    (s t : Finset (Fin (2*k))) (eqx : contacts G c x = s) (eqy : contacts G c y = t)
    (checked : pairBankCheck g cuts s t = true) : x = y := by
  obtain ⟨p,_,hp⟩ := List.any_eq_true.mp checked
  simp only [PairCut.check,Bool.and_eq_true] at hp
  exact pair_contact_cut len high c offx offy amb free s t eqx eqy p.cycle hp.2

#print axioms pair_bank_cut
end C8Skeleton.ContactMask
