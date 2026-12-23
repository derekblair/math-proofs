import MathProofs.Erdos151.RamseyDualCuts

/-! A 120-edge graph forces a 26/70 or 27/78 deletion.
The resulting second deletions need only the 50-edge floor at 21. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151

def CutFloors : Prop :=
  SixFloor 20 44 ∧ (SixFloor 19 37 ∨ SixFloor 21 50)

theorem SevenFloors.cuts (h : SevenFloors) : CutFloors := by
  rcases h with ⟨a,b⟩ | ⟨a,b⟩
  · exact ⟨b,.inl a⟩
  refine ⟨a,.inr ?_⟩
  intro W inst G S thin size
  exact le_trans (by decide : 2 * 50 ≤ 2 * 51) (b thin size)

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}

theorem CutFloors.no_middle (f : CutFloors) (h : Thin G S 6)
    (m : mass G S = 2 * cutFloor 6 S.card) (n : S.card = 20) : False := by
  have t := f.1 h n
  rw [n] at m
  change mass G S = 86 at m
  omega

theorem CutFloors.no26 (f : CutFloors) (h : Thin G S 7)
    (n : S.card = 26) (m : mass G S = 140) : False := by
  obtain ⟨left,right⟩ := h.cuts26 n m
  rcases f.2 with low | high
  · obtain ⟨v,u⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 14) left)
    obtain ⟨s,t,e⟩ := mem_filter.mp u
    simp only [List.mem_cons,List.not_mem_nil,or_false] at t
    rcases t with a | a
    · have := low (h.away s) a
      rw [a] at e
      change _ = 72 at e
      omega
    exact f.no_middle (h.away s) e a
  · obtain ⟨v,u⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 4) right)
    obtain ⟨s,t,e⟩ := mem_filter.mp u
    simp only [List.mem_cons,List.not_mem_nil,or_false] at t
    rcases t with a | a
    · exact f.no_middle (h.away s) e a
    have := high (h.away s) a
    rw [a] at e
    change _ = 98 at e
    omega

theorem CutFloors.no27 (f : CutFloors) (h : Thin G S 7)
    (n : S.card = 27) (m : mass G S = 156) : False := by
  obtain ⟨v,u⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 8) (h.cuts27 n m).1)
  obtain ⟨s,t,e⟩ := mem_filter.mp u
  exact f.no_middle (h.away s) e (List.mem_singleton.mp t)

theorem Thin.cut121 (h : Thin G S 8) (n : S.card = 34) (f : CutFloors) :
    242 ≤ mass G S := by
  have := h.no118 n
  obtain ⟨_,even⟩ := mass_even G S
  by_contra! small
  by_cases eq : mass G S = 238
  · obtain ⟨v,u⟩ := card_pos.mp (show 0 < S.card by omega)
    obtain ⟨a,b,_⟩ := h.second119 n eq v u
    exact f.no26 (h.away u) a b
  obtain ⟨v,u⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 10)
    (h.cuts120 n (by omega)).2)
  obtain ⟨s,t,e⟩ := mem_filter.mp u
  simp only [List.mem_cons,List.not_mem_nil,or_false] at t
  rcases t with a | a
  · rw [a] at e
    exact f.no26 (h.away s) a e
  rw [a] at e
  exact f.no27 (h.away s) a e

theorem ResidualGraph.cut121 {X : Fin 34 → Finset (Fin 34)} {lo hi : ℕ}
    (r : ResidualGraph lo hi X) (f : CutFloors) : ResidualGraph 121 hi X := by
  have t := r.thin34.cut121 (by simp) f
  rw [r.mass_eq] at t
  exact ⟨r.loopless,r.edge,t,r.upper,r.cap⟩

end Erdos151
