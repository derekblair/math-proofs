import SpecialMatchingPaths

namespace StrongCliqueWeighted.PairPaths

variable {V : Type*} [DecidableEq V]

def HasCross (G : SimpleGraph (V × Bool)) (S : Finset V) (x : V × Bool) : Prop :=
  ∃ y : V × Bool, y.1 ∈ S ∧ x.1 ≠ y.1 ∧ G.Adj x y

theorem cross_or_mate_cross (G : SimpleGraph (V × Bool)) (S : Finset V)
    (hs : StrongPairs G S) (x : V × Bool) (hx : x.1 ∈ S) (hS : 2 ≤ S.card) :
    HasCross G S x ∨ HasCross G S (mate x) := by
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < (S.erase x.1).card by
    rw [Finset.card_erase_of_mem hx]
    omega)
  obtain ⟨hne,haS⟩ := Finset.mem_erase.mp ha
  obtain ⟨b,c,h⟩ := hs.cross x.1 hx a haS hne.symm
  rcases bool_eq_or_flip x.2 b with he | he
  · exact Or.inl ⟨(a,c),haS,hne.symm,by simpa [he] using h⟩
  · exact Or.inr ⟨(a,c),haS,hne.symm,by simpa [mate,he] using h⟩

theorem hasLen_prepend_erase (G : SimpleGraph (V × Bool)) (S : Finset V)
    {x y : V × Bool} (hx : x.1 ∈ S) (hxy : G.Adj x y)
    {l : ℕ} (h : HasLen G (S.erase x.1) y l) :
    HasLen G S x (l+1) := by
  obtain ⟨t,hp,hl⟩ := h
  refine ⟨y::t,.prepend hx ?_ hxy (hp.mono (Finset.erase_subset _ _)),by simp [hl]⟩
  intro z hz
  exact ((Finset.mem_erase.mp (hp.mem_pairs z hz)).1).symm

theorem hasLen_prepend_mate_erase (G : SimpleGraph (V × Bool)) (S : Finset V)
    {x y : V × Bool} (hx : x.1 ∈ S) (hm : G.Adj x (mate x))
    (hxy : G.Adj (mate x) y) {l : ℕ} (h : HasLen G (S.erase x.1) y l) :
    HasLen G S x (l+2) := by
  obtain ⟨t,hp,hl⟩ := h
  refine ⟨mate x::y::t,.prependMate hx ?_ hm hxy (hp.mono (Finset.erase_subset _ _)),by simp [hl]⟩
  intro z hz
  exact ((Finset.mem_erase.mp (hp.mem_pairs z hz)).1).symm

/-- Reduces the arbitrary-length compatible path lemma to its two
short exceptional repairs. The premises are not claimed here. -/
theorem general_length_of_two_repairs
    (G : SimpleGraph (V × Bool))
    (repairThree : ∀ S : Finset V, StrongPairs G S → ∀ x y : V × Bool,
      x.1 ∈ S → y.1 ∈ S.erase x.1 → G.Adj x y →
      Special G (S.erase x.1) y → 4 ≤ S.card → HasLen G S x 3)
    (repairFour : ∀ S : Finset V, StrongPairs G S → ∀ x y : V × Bool,
      x.1 ∈ S → y.1 ∈ S.erase x.1 → G.Adj x y →
      Special G (S.erase x.1) (mate y) → 5 ≤ S.card → HasLen G S x 4) :
    ∀ (l : ℕ) (S : Finset V), StrongPairs G S → ∀ x : V × Bool,
      x.1 ∈ S → HasCross G S x → ¬Special G S x →
      1 ≤ l → l+1 ≤ S.card → HasLen G S x l := by
  classical
  intro l
  induction l using Nat.strong_induction_on with
  | h l ih =>
    intro S hS x hx hcross hns hl hsize
    obtain ⟨y,hy,hxy,hadj⟩ := hcross
    by_cases h₁ : l = 1
    · subst l
      exact one_of_contact hx hy hxy hadj
    by_cases h₂ : l = 2
    · subst l
      by_contra hc
      exact hns (special_of_no_two G S hS x hx (by omega) hc)
    let T := S.erase x.1
    have htS : T ⊆ S := Finset.erase_subset _ _
    have hYT : y.1 ∈ T := Finset.mem_erase.mpr ⟨hxy.symm,hy⟩
    have hTM : StrongPairs G T := hS.mono htS
    have hTC : T.card = S.card-1 := Finset.card_erase_of_mem hx
    by_cases hyC : HasCross G T y
    · by_cases hys : Special G T y
      · by_cases h₃ : l = 3
        · subst l
          exact repairThree S hS x y hx hYT hadj hys (by omega)
        · have hp := long_of_special G T hTM y hYT hys (l-1) (by omega) (by omega)
          have hh := hasLen_prepend_erase G S hx hadj hp
          simpa only [show l-1+1 = l by omega] using hh
      · have hp := ih (l-1) (by omega) T hTM y hYT hyC hys (by omega) (by omega)
        have hh := hasLen_prepend_erase G S hx hadj hp
        simpa only [show l-1+1 = l by omega] using hh
    · have hyMC := (cross_or_mate_cross G T hTM y hYT (by omega)).resolve_left hyC
      have hMT : (mate y).1 ∈ T := hYT
      have hm := hTM.matched y.1 hYT y.2
      have fromMate : HasLen G T (mate y) (l-2) → HasLen G S x l := by
        intro hp
        obtain ⟨v,hv,hvl⟩ := hp
        have hyPath : Path G T y (mate y::v) := by
          cases hv with
          | one hya hza hne had =>
            exact .oneMate hYT hza (by simpa using hne) hm had
          | oneMate hya hza hne hA hB =>
            exact (hyC ⟨_,hza,by simpa using hne,by simpa using hB⟩).elim
          | prepend hya hsep hA hp =>
            exact .prependMate hYT (by simpa using hsep) hm hA hp
          | prependMate hya hsep hA hB hp =>
            exact (hyC ⟨_,hp.start_mem,by simpa using hsep _ (by simp),by simpa using hB⟩).elim
        have hh := hasLen_prepend_erase G S hx hadj
          (show HasLen G T y (l-2+1) from ⟨mate y::v,hyPath,by simp [hvl]⟩)
        simpa only [show l-2+1+1 = l by omega] using hh
      by_cases hms : Special G T (mate y)
      · by_cases h₃ : l = 3
        · obtain ⟨z,hz,hzy,hzA⟩ := hyMC
          apply fromMate
          have hl' : l-2 = 1 := by omega
          rw [hl']
          exact one_of_contact hMT hz hzy hzA
        · by_cases h₄ : l = 4
          · subst l
            exact repairFour S hS x y hx hYT hadj hms (by omega)
          · apply fromMate
            exact long_of_special G T hTM (mate y) hMT hms (l-2) (by omega) (by omega)
      · apply fromMate
        exact ih (l-2) (by omega) T hTM (mate y) hMT hyMC hms (by omega) (by omega)

#print axioms general_length_of_two_repairs
end StrongCliqueWeighted.PairPaths
