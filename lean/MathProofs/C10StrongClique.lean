import MathProofs.C10StrongClique.Compression
import MathProofs.C10StrongClique.Tail
import MathProofs.C10StrongClique.Ports.Main

/-! Strong-clique profile for finite simple graphs without ordinary
ten-cycles. The lower bounds hold at every degree. The middle upper
bounds are isolated as a bounded obstruction problem. -/

namespace C10Profile

theorem exact_three : IsGreatest (sizes 3) 10 := by
  refine ⟨attained 3,?_⟩
  rintro _ ⟨V,_,G,H,_,_,sub,strong,_,cap,rfl⟩
  exact Cubic.upper sub strong cap

theorem exact_four : IsGreatest (sizes 4) 18 := by
  refine ⟨attained 4,?_⟩
  rintro _ ⟨V,_,G,H,_,_,sub,strong,free,cap,rfl⟩
  by_contra! h
  obtain ⟨k,w,A,_,L,K,_,_,c,m,inc,st,no,deg,sz,_⟩ :=
    compress (by decide : 4 ≤ 4) (by decide) sub strong free cap h
  have eq : k = 5 := le_antisymm (w.2.2.2.2.2.1 rfl) w.2.2.1
  subst k
  have b := Ports.cap_four inc st no deg m
  change K.edgeFinset.card = 19 at sz
  omega

theorem exact_verified (d : ℕ) (range : d ≤ 4 ∨ 11 ≤ d) :
    IsGreatest (sizes d) (target d) := by
  rcases range with h|h
  · by_cases l : d ≤ 2
    · exact exact_small d l
    by_cases a : d = 3
    · subst d; exact exact_three
    · rw [show d = 4 by omega]; exact exact_four
  · rw [tail_eq (by omega)]
    exact exact_tail d h

/-- Matching numbers still to be excluded, grouped by degree cap. -/
def remaining (d k : ℕ) : Prop :=
  (5 ≤ d ∧ d ≤ 6 ∧ k = 5) ∨ (d = 7 ∧ 5 ≤ k ∧ k ≤ 6) ∨
  (d = 8 ∧ 5 ≤ k ∧ k ≤ 7) ∨ (9 ≤ d ∧ d ≤ 10 ∧ 6 ≤ k ∧ k ≤ 7)

theorem cases_left {d k : ℕ} (lo : 5 ≤ d) (w : window d k) (o : Obstruction d k) :
    remaining d k := by
  obtain ⟨V,_,G,H,_,_,c,m,sub,strong,free,cap,count,_⟩ := o
  have a : ¬ (d = 5 ∧ k = 6) := by
    rintro ⟨rfl,rfl⟩
    have := Ports.cap_five sub strong free cap m
    change H.edgeFinset.card = 23 at count
    omega
  have mid : ¬ (d = 6 ∧ k = 6) := by
    rintro ⟨rfl,rfl⟩
    have := Ports.cap_six sub strong free cap m
    change H.edgeFinset.card = 29 at count
    omega
  have b : ¬ (d = 7 ∧ k = 7) := by
    rintro ⟨rfl,rfl⟩
    have := Ports.cap_seven sub strong free cap m
    change H.edgeFinset.card = 35 at count
    omega
  unfold window at w
  unfold remaining
  omega

/-- The full proposed profile at any cap is equivalent to excluding
a bounded family of graphs at that cap. -/
theorem exact_iff (d : ℕ) : IsGreatest (sizes d) (target d) ↔
    ∀ k, remaining d k → ¬ Obstruction d k := by
  constructor
  · rintro h k _ ⟨V,_,G,H,_,_,_,_,sub,strong,free,cap,count,_⟩
    have a := h.2 (show target d + 1 ∈ sizes d from
      ⟨V,inferInstance,G,H,inferInstance,inferInstance,sub,strong,free,cap,count⟩)
    omega
  · intro no
    by_cases r : d ≤ 4 ∨ 11 ≤ d
    · exact exact_verified d r
    refine ⟨attained d,?_⟩
    rintro _ ⟨V,_,G,H,_,_,sub,strong,free,cap,rfl⟩
    by_contra! h
    obtain ⟨k,w,o⟩ := compress (by omega) (by omega) sub strong free cap h
    exact no k (cases_left (by omega) w o) o

theorem profile_iff : (∀ d, IsGreatest (sizes d) (target d)) ↔
    ∀ d k, remaining d k → ¬ Obstruction d k := forall_congr' exact_iff

end C10Profile
