import C8PairedMaskBank

namespace C8Skeleton.ContactMask
open Finset

/-- A contact type is active only if a real outsider sees an edge of H. -/
def ActiveType {k : ℕ} {V : Type*} (G H : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (c : Fin (2*k) ↪ V)
    (s : Finset (Fin (2*k))) : Prop :=
  ∃ x, (∀ i, x ≠ c i) ∧ (contacts H c x).Nonempty ∧ contacts G c x = s

/-- Splitting on a used contact type discards every type with a certified
eight-cycle obstruction against it. This does not constrain its own
multiplicity. -/
theorem split_active_types {k : ℕ} {V : Type*} {G H : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    {g : Graph} {c : Fin (2*k) ↪ V} (len : g.length = 2*k)
    (high : ∀ i : Fin (2*k), adj g i.val (2*k) = false ∧ adj g i.val (2*k+1) = false)
    (amb : ∀ i j : Fin (2*k), adj g i.val j.val = true ↔ G.Adj (c i) (c j))
    (free : ¬ ∃ z : V, ∃ p : G.Walk z z, p.IsCycle ∧ p.length = 8)
    (bank : List (Finset (Fin (2*k)))) (pivot : Finset (Fin (2*k)))
    (ban : List (Finset (Fin (2*k))))
    (covered : ∀ s, ActiveType G H c s → s ∈ bank)
    (witness : ∀ t ∈ ban, t ≠ pivot ∧ ∃ w : Nat,
      cycleWitness (twoOutsideGraph g (maskList pivot) (maskList t) false) w = true) :
    (∀ s, ActiveType G H c s → s ∈ bank.filter (fun t => decide (t ≠ pivot))) ∨
    (∀ s, ActiveType G H c s → s ∈ bank.filter (fun t => decide (t ∉ ban))) := by
  by_cases P : ActiveType G H c pivot
  · right
    intro s S
    apply List.mem_filter.mpr
    refine ⟨covered s S, decide_eq_true ?_⟩
    intro hb
    obtain ⟨hne,w,hw⟩ := witness s hb
    obtain ⟨x,ox,_,eqx⟩ := P
    obtain ⟨y,oy,_,eqy⟩ := S
    have eq := pair_contact_cut len high c ox oy amb free pivot s eqx eqy w hw
    subst y
    exact hne (eqy.symm.trans eqx)
  · left
    intro s S
    exact List.mem_filter.mpr ⟨covered s S,
      decide_eq_true (fun e => P (e ▸ S))⟩

#print axioms split_active_types
end C8Skeleton.ContactMask
