-- Checked together with PumpCheck.lean and Splice.lean by verify-lean.sh.

namespace PetersenFiveSplice

/-- Convert a checked route through boundary matchings into a Hamiltonian
walk in the joined graph. The two edge witnesses are the retained exterior
segments and the replacement interior segments, respectively. -/
theorem hamilton_of_checked_boundary_route {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} (M E : Array Nat) (anchor : Nat → V)
    (ok : PetersenFivePump.explicitRoute M E = true)
    (inside : ∀ a b, PetersenFivePump.supported M a → a<12 → b<12 → M[a]! = b →
      PetersenFivePump.supported M b ∧ G.Reachable (anchor a) (anchor b))
    (outside : ∀ a b, PetersenFivePump.supported M a → a<14 → E[a]! = b →
      PetersenFivePump.supported M b ∧ G.Reachable (anchor a) (anchor b))
    (every : ∀ x, ∃ i, PetersenFivePump.supported M i ∧ G.Reachable x (anchor i))
    {s t : V} (hst : s≠t)
    (ds : ∀ a b, G.Adj s a → G.Adj s b → a=b)
    (dt : ∀ a b, G.Adj t a → G.Adj t b → a=b)
    (cap : ∀ v a b c, G.Adj v a → G.Adj v b → G.Adj v c → a=b ∨ a=c ∨ b=c) :
    ∃ p : G.Walk s t, p.IsHamiltonian := by
  let R := fun a b => (a<14 ∧ E[a]! = b) ∨ (a<12 ∧ b<12 ∧ M[a]! = b)
  have step : ∀ a b, PetersenFivePump.supported M a → R a b →
      PetersenFivePump.supported M b ∧ G.Reachable (anchor a) (anchor b) := by
    intro a b hs h
    rcases h with ⟨ha,hb⟩ | ⟨ha,hb,hc⟩
    · exact outside a b hs ha hb
    · exact inside a b hs ha hb hc
  have lift : ∀ x xs, PetersenFivePump.supported M x → (x::xs).IsChain R →
      (x::xs).IsChain (fun a b => G.Reachable (anchor a) (anchor b)) := by
    intro x xs
    induction xs generalizing x with
    | nil => intro _ _; simp
    | cons y ys ih =>
      intro hs hc
      obtain ⟨hb,ht⟩ := List.isChain_cons_cons.mp hc
      obtain ⟨hb',edge⟩ := step x y hs hb
      exact List.IsChain.cons_cons edge (ih y hb' ht)
  obtain ⟨route,hh,_,hchain,hheavy⟩ := PetersenFivePump.route_sound M E ok
  have reach : route.IsChain (fun a b => G.Reachable (anchor a) (anchor b)) := by
    cases route with
    | nil => simp
    | cons a rest =>
      have ha : a=12 := by simpa using hh
      subst a
      exact lift 12 rest (Or.inr (Or.inl rfl)) hchain
  refine hamilton_of_fragment_anchors anchor _ route reach (fun _ _ h => h) ?_ hst ds dt cap
  · intro x
    obtain ⟨i,h,hr⟩ := every x
    exact ⟨i,hheavy i h,hr⟩

#print axioms hamilton_of_checked_boundary_route
end PetersenFiveSplice
