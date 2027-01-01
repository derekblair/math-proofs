import MathProofs.Erdos151.RamseyPriority96

/-! A vertex inequality characterizes the tie rule in both directions.
After the earlier copy tests and two exclusions, only two such tests
remain. The external exclusions are hypotheses throughout. -/
noncomputable section
open Finset
namespace Erdos151.Window96
open Window94
variable {V : Type} {G : SimpleGraph V} {S : Finset V} {d c b : ℕ}

/-- The extra unit is available only at degrees allowed to tie. -/
def LocalTest (G : SimpleGraph V) (S : Finset V) (d c b : ℕ) : Prop :=
  (∃ v ∈ S, (neighborsIn G S v).card = d ∧ mass G (dual G S v) = 2*c) ∧
  ∀ w ∈ S, let a := (neighborsIn G S w).card
           rowsum G S w + 5*a ≤ b + a*a + (if 5 ≤ a ∧ a ≤ d then 1 else 0)

theorem local_iff (h : Thin G S 7) (m : mass G S = 136)
    (cost : 2*c + 2*(d*d) + 2*b = 10*d + 134) :
    Priority G S d c ↔ LocalTest G S d c b := by
  constructor
  · rintro ⟨⟨v,i,e,k,cut,best⟩,tie⟩
    obtain ⟨deg,eqc⟩ := Prod.mk.inj (List.mem_singleton.mp k)
    subst e
    refine ⟨⟨v,i,deg,cut⟩,?_⟩
    intro w j
    have root : score G S v = 2*c + 2*(d*d) := by rw [score,deg,cut]
    have cmp := best w j
    have eq : score G S w + 2 * rowsum G S w =
        136 + 2*((neighborsIn G S w).card * (neighborsIn G S w).card) := by
      have := h.mass_split j
      unfold score
      omega
    dsimp only
    split
    · omega
    next no =>
      have notBest : ¬ leastAt G S w := fun a => no (tie w j a)
      by_contra! gt
      apply notBest
      intro x l
      have := best x l
      omega
  rintro ⟨⟨v,i,deg,cut⟩,bound⟩
  have root : score G S v = 2*c + 2*(d*d) := by rw [score,deg,cut]
  have all (w : V) (j : w ∈ S) :
      score G S v + 10*(neighborsIn G S w).card ≤ score G S w + 10*d ∧
      (score G S w + 10*d ≤ score G S v + 10*(neighborsIn G S w).card →
        5 ≤ (neighborsIn G S w).card ∧ (neighborsIn G S w).card ≤ d) := by
    have limit := bound w j
    dsimp only at limit
    have := h.mass_split j
    unfold score at root ⊢
    split at limit <;> omega
  refine ⟨⟨v,i,c,List.mem_singleton.mpr (by rw [deg]),cut,?_⟩,?_⟩
  · intro w j
    rw [deg]
    exact (all w j).1
  intro w j best
  apply (all w j).2
  rw [← deg]
  exact best v i

theorem two_left [Fintype V] (h : Thin G S 7) (n : S.card = 25) (m : mass G S = 136)
    (first : ¬ Minimum G S 10 through76)
    (a : ¬ LocalTest G S 6 33 28) (b : ¬ LocalTest G S 5 40 27) :
    LocalTest G S 6 34 27 ∨ LocalTest G S 5 39 28 := by
  obtain ⟨_,p,k,best⟩ := priority h n m first
  simp only [above76,List.mem_cons,List.not_mem_nil,or_false] at k
  rcases k with rfl|rfl|rfl|rfl
  · exact .inr ((local_iff (d := 5) (c := 39) (b := 28) h m (by decide)).mp best)
  · exact (b ((local_iff (d := 5) (c := 40) (b := 27) h m (by decide)).mp best)).elim
  · exact (a ((local_iff (d := 6) (c := 33) (b := 28) h m (by decide)).mp best)).elim
  exact .inl ((local_iff (d := 6) (c := 34) (b := 27) h m (by decide)).mp best)

end Erdos151.Window96
