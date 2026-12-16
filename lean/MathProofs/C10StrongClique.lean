import MathProofs.C10StrongClique.Compression
import MathProofs.C10StrongClique.Tail
import MathProofs.C10StrongClique.Contacts.Five.Main
import MathProofs.C10StrongClique.Contacts.Seven
import MathProofs.C10StrongClique.Middle.Eight
import MathProofs.C10StrongClique.Middle.TenCover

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

theorem exact_five : IsGreatest (sizes 5) 22 := by
  refine ⟨attained 5,?_⟩
  rintro _ ⟨V,_,G,H,_,_,sub,strong,free,cap,rfl⟩
  by_contra! h
  obtain ⟨k,w,A,_,L,K,_,_,c,m,inc,st,no,deg,sz,_⟩ :=
    compress (d := 5) (by decide) (by decide) sub strong free cap h
  change K.edgeFinset.card = 23 at sz
  unfold window at w
  rcases (show k = 5 ∨ k = 6 by omega) with rfl | rfl
  · have := Contacts.Five.upper inc st no deg m
    omega
  · have := Ports.cap_five inc st no deg m
    omega

theorem exact_ten : IsGreatest (sizes 10) 54 := by
  refine ⟨attained 10,?_⟩
  rintro _ ⟨V,_,G,H,_,_,sub,strong,free,cap,rfl⟩
  by_contra! h
  obtain ⟨k,w,A,_,L,K,_,_,c,m,inc,st,no,deg,sz,_⟩ :=
    compress (d := 10) (by decide) (by decide) sub strong free cap h
  unfold window at w
  rcases (show k = 6 ∨ k = 7 by omega) with rfl|rfl
  · change K.edgeFinset.card = 55 at sz
    have cover := Middle.via_cover (g := 5) (.inr ⟨rfl,rfl,rfl⟩) inc st no deg m.small (by omega)
    have := Middle.cover_ten inc st no deg cover
    omega
  · have := Contacts.seven (by decide : 8 ≤ 10) le_rfl inc st no deg m
    omega

theorem exact_linear (d : ℕ) (h : 10 ≤ d) : IsGreatest (sizes d) (9*d-36) := by
  by_cases e : d = 10
  · subst d; exact exact_ten
  exact exact_tail d (by omega)

theorem exact_verified (d : ℕ) (range : d ≤ 5 ∨ 10 ≤ d) :
    IsGreatest (sizes d) (target d) := by
  rcases range with h|h
  · by_cases l : d ≤ 2
    · exact exact_small d l
    by_cases a : d = 3
    · subst d; exact exact_three
    by_cases b : d = 4
    · subst d; exact exact_four
    rw [show d = 5 by omega]; exact exact_five
  · rw [tail_eq (by omega)]
    exact exact_linear d h

/-- Matching numbers still to be excluded, grouped by degree cap. -/
def remaining (d k : ℕ) : Prop :=
  (6 ≤ d ∧ d ≤ 7 ∧ k = 5) ∨ (7 ≤ d ∧ d ≤ 9 ∧ k = 6)

theorem cases_left {d k : ℕ} (lo : 6 ≤ d) (hi : d ≤ 9) (w : window d k) (o : Obstruction d k) :
    remaining d k := by
  obtain ⟨V,_,G,H,_,_,c,m,sub,strong,free,cap,count,_⟩ := o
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
  have low : ¬ (d = 8 ∧ k = 5) := by
    rintro ⟨rfl,rfl⟩
    have := Middle.eight sub strong free cap m.small
    change H.edgeFinset.card = 40 at count
    omega
  have high : ¬ (8 ≤ d ∧ d ≤ 10 ∧ k = 7) := by
    rintro ⟨l,u,rfl⟩
    have := Contacts.seven l u sub strong free cap m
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
    by_cases r : d ≤ 5 ∨ 10 ≤ d
    · exact exact_verified d r
    refine ⟨attained d,?_⟩
    rintro _ ⟨V,_,G,H,_,_,sub,strong,free,cap,rfl⟩
    by_contra! h
    obtain ⟨k,w,o⟩ := compress (by omega) (by omega) sub strong free cap h
    exact no k (cases_left (by omega) (by omega) w o) o

theorem profile_iff : (∀ d, IsGreatest (sizes d) (target d)) ↔
    ∀ d k, remaining d k → ¬ Obstruction d k := forall_congr' exact_iff

end C10Profile
