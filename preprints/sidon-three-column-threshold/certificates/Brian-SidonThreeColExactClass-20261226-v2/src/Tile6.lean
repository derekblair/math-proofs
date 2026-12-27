import Near
open Finset
namespace ThreeColLower

theorem equation_of_cover (A : Finset ℕ) (b d n : ℕ) (hb : 0<b ∧ b<d)
    (cover : ∃ a∈A, ∃ c∈({0,b,d}:Finset ℕ), a+c=n)
    (uniq : ∀ a∈A, ∀ c∈({0,b,d}:Finset ℕ), ∀ a'∈A, ∀ c'∈({0,b,d}:Finset ℕ),
      a+c=a'+c' → a=a' ∧ c=c') :
    term A n 0+term A n b+term A n d=1 := by
  let B : Finset ℕ := {0,b,d}
  let C := B.filter (fun c => c≤n ∧ n-c∈A)
  obtain ⟨a,ha,c,hc,he⟩ := cover
  have hcm : c∈C := by
    refine mem_filter.mpr ⟨hc,?_,?_⟩
    · omega
    · rwa [show n-c=a by omega]
  have hC : C = {c} := by
    ext e
    constructor
    · intro hm
      rcases mem_filter.mp hm with ⟨hB,hlt,hA⟩
      have hh := uniq (n-e) hA e hB a ha c hc (by omega)
      simpa using hh.2
    · intro hm
      have hec : e=c := by simpa using hm
      subst e
      exact hcm
  have hcard : C.card=1 := by simp [hC]
  have hsum' : 1 = ∑ c ∈ B, term A n c := by
    calc
      1 = C.card := hcard.symm
      _ = ∑ c ∈ B, (if c≤n ∧ n-c∈A then 1 else 0) := card_filter _ _
      _ = ∑ c ∈ B, term A n c := by
        apply sum_congr rfl
        intro c _
        by_cases h : c≤n <;> simp [term,indicator,h]
  have h01 : 0 ∉ ({b,d}:Finset ℕ) := by
    have hn : 0 ≠ b := by omega
    have hd : 0 ≠ d := by omega
    simp [hn,hd]
  have h17 : b ∉ ({d}:Finset ℕ) := by
    have hn : b ≠ d := by omega
    simp [hn]
  change 1 = ∑ c ∈ ({0,b,d}:Finset ℕ), term A n c at hsum'
  rw [sum_insert h01,sum_insert h17,sum_singleton] at hsum'
  omega

theorem tile6_middle (A : Finset ℕ) (b : ℕ) (hb : 1≤b ∧ b≤5)
    (eqn : ∀ n<9, term A n 0+term A n b+term A n 6=1) : b=3 := by
  have h0 := eqn 0 (by decide)
  have h1 := eqn 1 (by decide)
  have h2 := eqn 2 (by decide)
  have h3 := eqn 3 (by decide)
  have h4 := eqn 4 (by decide)
  have h5 := eqn 5 (by decide)
  have h6 := eqn 6 (by decide)
  have h7 := eqn 7 (by decide)
  have h8 := eqn 8 (by decide)
  have hb1 := hb.1
  have hb5 := hb.2
  interval_cases b <;> norm_num [term] at h0 h1 h2 h3 h4 h5 h6 h7 h8 <;> omega

theorem tile6_period (A : Finset ℕ) (N n : ℕ) (hn : n<N) (h9 : 9≤n)
    (eqn : ∀ n<N, term A n 0+term A n 3+term A n 6=1) :
    indicator A n=indicator A (n-9) := by
  have h := eqn n hn
  have h' := eqn (n-3) (by omega)
  have heq1 : n-3-3=n-6 := by omega
  have heq2 : n-3-6=n-9 := by omega
  have ha : 3≤n := by omega
  have hb : 6≤n := by omega
  have hc : 3≤n-3 := by omega
  have hd : 6≤n-3 := by omega
  simp [term,ha,hb] at h
  simp [term,hc,hd,heq1,heq2] at h'
  omega

theorem tile6_pattern (A : Finset ℕ) (N : ℕ) (hN : 9≤N)
    (eqn : ∀ n<N, term A n 0+term A n 3+term A n 6=1) :
    ∀ n, n<N → indicator A n=(if n%9<3 then 1 else 0) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases h9 : 9≤n
    · rw [tile6_period A N n hn h9 eqn, ih (n-9) (by omega) (by omega)]
      have hm : (n-9)%9=n%9 := by omega
      simp [hm]
    · have h0 := eqn 0 (by omega)
      have h1 := eqn 1 (by omega)
      have h2 := eqn 2 (by omega)
      have h3 := eqn 3 (by omega)
      have h4 := eqn 4 (by omega)
      have h5 := eqn 5 (by omega)
      have h6 := eqn 6 (by omega)
      have h7 := eqn 7 (by omega)
      have h8 := eqn 8 (by omega)
      have hlt : n≤8 := by omega
      interval_cases n <;> norm_num [term] at h0 h1 h2 h3 h4 h5 h6 h7 h8 ⊢ <;> omega

end ThreeColLower
#print axioms ThreeColLower.equation_of_cover
#print axioms ThreeColLower.tile6_middle
#print axioms ThreeColLower.tile6_period
#print axioms ThreeColLower.tile6_pattern
