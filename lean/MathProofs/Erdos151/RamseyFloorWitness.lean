import MathProofs.Erdos151.RamseyDualCuts

/-! The remaining 20-vertex floor can be tested by extending tight cuts
on fourteen or fifteen vertices. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {S : Finset V}

theorem Thin.cuts19_at36 (h : Thin G S 6) (n : S.card = 19) (m : mass G S = 72) :
    7 ≤ (cutsAt G S 5 [14]).card :=
  h.count_cuts n m 6 50 (by decide)
    (fun v u => by simpa [cutFloor] using (edge_bounds 5 (by decide) (h.away u)).2)
    (by decide) (by decide +kernel)

theorem Thin.cuts21_at50 (h : Thin G S 6) (n : S.card = 21) (m : mass G S = 100) :
    1 ≤ (cutsAt G S 5 [15]).card :=
  h.count_cuts n m 8 62 (by decide)
    (fun v u => by simpa [cutFloor] using (edge_bounds 5 (by decide) (h.away u)).2)
    (by decide) (by decide +kernel)

theorem Thin.cuts20_at43 (h : Thin G S 6) (n : S.card = 20) (m : mass G S = 86) :
    4 ≤ (cutsAt G S 5 [14,15]).card :=
  h.count_cuts n m 8 52 (by decide)
    (fun v u => by simpa [cutFloor] using (edge_bounds 5 (by decide) (h.away u)).2)
    (by decide) (by decide +kernel)

/-- Reconstructing only these rooted cases suffices to prove the open floor. -/
theorem sixFloor20_iff :
    SixFloor 20 44 ↔
    ∀ {W : Type} [Fintype W] {A : SimpleGraph W} {T : Finset W},
      Thin A T 6 → T.card = 20 → mass A T = 86 →
      (∀ x ∈ T, 3 ≤ (neighborsIn A T x).card) →
      4 ≤ (cutsAt A T 5 [14,15]).card → False := by
  constructor
  · intro f W inst A T h n m _ _
    have := f h n
    omega
  · intro test W inst A T h n
    by_contra! small
    have lb := h.fortythree_edges n
    obtain ⟨_,ev⟩ := mass_even A T
    have m : mass A T = 86 := by omega
    exact test h n m (fun _ u => h.min20_at43 n m.le u) (h.cuts20_at43 n m)

/-- The four finite extension problems share the same two core orders. -/
def NoFloorExtension (n e q b : ℕ) : Prop :=
  ∀ {W : Type} [Fintype W] {A : SimpleGraph W} {T : Finset W}, Thin A T 6 →
    T.card = n → mass A T = 2 * e → ∀ v ∈ T,
    (dual A T v).card = q → mass A (dual A T v) = 2 * b → False

theorem six_floors_of_extensions
    (a : NoFloorExtension 19 36 14 20) (b : NoFloorExtension 20 43 14 20)
    (c : NoFloorExtension 20 43 15 25) (d : NoFloorExtension 21 50 15 25) :
    SixFloor 19 37 ∧ SixFloor 20 44 ∧ SixFloor 21 51 := by
  refine ⟨?_,sixFloor20_iff.mpr ?_,?_⟩
  · intro W inst A T h n
    by_contra! small
    have lb := (edge_bounds 6 (by decide) h).2
    rw [n] at lb
    change 72 ≤ _ at lb
    obtain ⟨_,ev⟩ := mass_even A T
    have m : mass A T = 72 := by omega
    obtain ⟨v,u⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 7) (h.cuts19_at36 n m))
    obtain ⟨hv,q,eq⟩ := mem_filter.mp u
    have z := List.mem_singleton.mp q
    rw [z] at eq
    exact a h n m v hv z eq
  · intro W inst A T h n m _ count
    obtain ⟨v,u⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 4) count)
    obtain ⟨hv,q,eq⟩ := mem_filter.mp u
    rcases List.mem_cons.mp q with z | other
    · rw [z] at eq
      exact b h n m v hv z eq
    · have z := List.mem_singleton.mp other
      rw [z] at eq
      exact c h n m v hv z eq
  · intro W inst A T h n
    by_contra! small
    have lb := h.fifty_edges n
    obtain ⟨_,ev⟩ := mass_even A T
    have m : mass A T = 100 := by omega
    obtain ⟨v,u⟩ := card_pos.mp (h.cuts21_at50 n m)
    obtain ⟨hv,q,eq⟩ := mem_filter.mp u
    have z := List.mem_singleton.mp q
    rw [z] at eq
    exact d h n m v hv z eq

end Erdos151
