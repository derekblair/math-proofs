
namespace Tokushige34.Grid
open WeightedNatLaw Tokushige34.BankGen

theorem origEx_eq : row10bank = bank := rfl
theorem origOrd_eq : row12bank = Tokushige34.Ordinary4.ordinaryBank := rfl
theorem tailEx_eq : row10bank = Tokushige34.Hull17.banks10.flatMap Prod.fst := rfl
theorem tailOrd_eq : row12bank = Tokushige34.Hull17.banks12.flatMap Prod.fst := rfl

theorem exCov_actual : exCoverage (row10bank.map decodeBank10) := by
  intro w hw
  obtain ⟨l,hl,he⟩ := full_exceptional_bank_covers w.1.1 w.1.2 w.2 hw.1 hw.2.1 hw.2.2
  exact ⟨decodeBank10 l,List.mem_map.mpr ⟨l,hl,rfl⟩,he⟩

theorem ordCov_actual : ordCoverage (row12bank.map decodeBank12) := by
  intro w hw
  obtain ⟨l,hl,he⟩ := full_ordinary_bank_covers w.1.1 w.1.2 w.2 hw.1 hw.2.1 hw.2.2
  exact ⟨decodeBank12 l,List.mem_map.mpr ⟨l,hl,rfl⟩,he⟩

theorem legalRawFor (n base : Nat)
    (blocks : List (List (List Nat) × List Tokushige34.Hull17.Witness))
    (hb : blocks.all (Tokushige34.Hull17.blockLegal n base) = true)
    (l : List Nat) (hl : l ∈ blocks.flatMap Prod.fst) :
    legalLaw n (l.map (fun p => (p/base,p%base))) := by
  obtain ⟨bk,hk,hl⟩ := List.mem_flatMap.mp hl
  intro z hz
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hz
  change p/base/35+p/base%35 ≤ n
  exact of_decide_eq_true
    (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hb bk hk) l hl) p hp)

theorem legalEx (l : List Nat) (h : l ∈ row10bank) : legalLaw 10 (decodeBank10 l) := by
  rw [tailEx_eq] at h
  exact legalRawFor 10 2048 _ Tokushige34.Hull17.legalAll10 l h

theorem legalOrd (l : List Nat) (h : l ∈ row12bank) : legalLaw 12 (decodeBank12 l) := by
  rw [tailOrd_eq] at h
  exact legalRawFor 12 8192 _ Tokushige34.Hull17.legalAll12 l h

theorem expectSupport (l : Law) (f g : Nat → Nat)
    (h : ∀ z ∈ l, f z.1=g z.1) : expect f l = expect g l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨v,w⟩
    simp only [expect]
    rw [h (v,w) List.mem_cons_self,ih fun z hz => h z (List.mem_cons_of_mem _ hz)]

theorem rank4_identity (k : Nat) (hk : admissible 34 k) :
    (if bankBad 4 k then 1 else 0) = failPair (keyPair k) := by
  have he := stageFail_zero_iff (k/35) (k%35) hk
  have hh : (bankBad 4 k = false) ↔ stageFail (k/35) (k%35) = 0 := by
    rw [he]
    simp [bankBad,hues,inBand,codeHue]
  have hle := stageFail_le (k/35) (k%35)
  change (if bankBad 4 k then 1 else 0) = stageFail (k/35) (k%35)
  cases e : bankBad 4 k
  · exact (hh.mp e).symm
  · have ne : stageFail (k/35) (k%35) ≠ 0 := by
      intro hzero
      have e' := hh.mpr hzero
      rw [e] at e'
      cases e'
    simp [e]
    omega

theorem actual_rank4_supplied (a b g : List Nat)
    (ha : a ∈ row12bank) (hb : b ∈ row12bank) (hg : g ∈ row10bank) :
    expect (fun k => if bankBad 4 k then 1 else 0)
      (conv (conv (decodeBank12 a) (decodeBank12 b)) (decodeBank10 g)) ≤ 20465273736 := by
  have h₁ := legalOrd a ha
  have h₂ := legalOrd b hb
  have h₃ := legalEx g hg
  have hl := legalConv 24 10 _ _ (legalConv 12 12 _ _ h₁ h₂ (by decide)) h₃ (by decide)
  rw [expectSupport _ (fun k => if bankBad 4 k then 1 else 0) (fun k => failPair (keyPair k))
      (fun z hz => rank4_identity z.1 (hl z hz)),
    rank4_pair_law _ _ _ h₁ h₂ h₃]
  apply Nat.le_trans
  · apply Tokushige34.Bellman.successive_max_domination (banks :=
      [Tokushige34.Ordinary4.decoded12,Tokushige34.Ordinary4.decoded12,decodedBank])
    change pairLaw (decodeBank12 a) ∈ Tokushige34.Ordinary4.decoded12 ∧
      pairLaw (decodeBank12 b) ∈ Tokushige34.Ordinary4.decoded12 ∧
      pairLaw (decodeBank10 g) ∈ decodedBank ∧ True
    rw [origOrd_eq] at ha hb
    rw [origEx_eq] at hg
    exact ⟨List.mem_map.mpr ⟨a,ha,by simp [pairLaw,decodeBank12,keyPair,Tokushige34.Ordinary4.dec12,
        Tokushige34.Ordinary4.unpack12,List.map_map]⟩,
      List.mem_map.mpr ⟨b,hb,by simp [pairLaw,decodeBank12,keyPair,Tokushige34.Ordinary4.dec12,
        Tokushige34.Ordinary4.unpack12,List.map_map]⟩,
      List.mem_map.mpr ⟨g,hg,by simp [pairLaw,decodeBank10,keyPair,decode,List.map_map]⟩,trivial⟩
  · exact Nat.le_of_eq Tokushige34.Ordinary4.rank4_full_supplied_banks

theorem codeHueOrd (h : Nat) (l : List Nat) :
    WeightedNatLaw.scoreLaw (fun k => codeHue 12 k h) (decodeBank12 l) =
      Tokushige34.Hull17.packedScoreLaw 12 8192 h l := by
  simp [WeightedNatLaw.scoreLaw,decodeBank12,Tokushige34.Hull17.packedScoreLaw,List.map_map,
    codeHue,Tokushige34.Hull17.testCount,beq_iff_eq]

theorem codeHueEx (h : Nat) (l : List Nat) :
    WeightedNatLaw.scoreLaw (fun k => codeHue 10 k h) (decodeBank10 l) =
      Tokushige34.Hull17.packedScoreLaw 10 2048 h l := by
  simp [WeightedNatLaw.scoreLaw,decodeBank10,Tokushige34.Hull17.packedScoreLaw,List.map_map,
    codeHue,Tokushige34.Hull17.testCount,beq_iff_eq]

theorem actual_later_supplied (a b g : List Nat)
    (ha : a ∈ row12bank) (hb : b ∈ row12bank) (hg : g ∈ row10bank)
    (r : Nat) (h5 : 5 ≤ r) (h22 : r ≤ 22) :
    expect (fun k => if bankBad r k then 1 else 0)
      (conv (conv (decodeBank12 a) (decodeBank12 b)) (decodeBank10 g)) ≤
      3*(Tokushige34.Hull17.benchmark[r-5]?).getD 0 := by
  apply threeHueLaw_bound
  intro hue hh
  have h₁ := legalOrd a ha
  have h₂ := legalOrd b hb
  have h₃ := legalEx g hg
  have h12 := legalConv 12 12 _ _ h₁ h₂ (by decide)
  rw [scoreConvHue _ _ 24 10 hue h12 h₃ (by decide),
    scoreConvHue _ _ 12 12 hue h₁ h₂ (by decide),
    codeHueOrd,codeHueOrd,codeHueEx]
  rw [outside,Tokushige34.Hull17.expect_pair_comm]
  exact Tokushige34.Hull17.supplied_one_hue_bound hue r h5 h22 hh a b g
    (tailOrd_eq ▸ ha) (tailOrd_eq ▸ hb) (tailEx_eq ▸ hg)

def verifiedBudget (r : Nat) : Nat :=
  if r=4 then 20465273736 else 3*(Tokushige34.Hull17.benchmark[r-5]?).getD 0
theorem verifiedRoom : (finalRows.map verifiedBudget).sum < 46438023168 := by decide

theorem concrete_banks_supply :
    banksSupply (row12bank.map decodeBank12) (row10bank.map decodeBank10) verifiedBudget := by
  intro r hr x hx y hy z hz
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hy
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hz
  by_cases he : r=4
  · subst r
    exact actual_rank4_supplied a b g ha hb hg
  · have h5 : 5 ≤ r := by simp [finalRows] at hr; omega
    have h22 : r ≤ 22 := by simp [finalRows] at hr; omega
    simpa [verifiedBudget,he] using actual_later_supplied a b g ha hb hg r h5 h22

theorem nine_physical_grid_profiles
    (a b : Nat) (ha : a ∈ hues) (hb : b ∈ hues)
    (center : Nat → Word) (hc : ∀ r, valid (center r)) :
    ∃ w ∈ pool,
      (∀ r ∈ hues, ∀ h ∈ hues, inBand (r+1) (wordPrefixCount (atCell w) a b r h)) ∧
      (∀ r, 4 ≤ r → ∀ h ∈ hues, inBand r (countHue (center r) w h)) :=
  actual_grid_exists_conditional_banks a b ha hb center hc _ _ ordCov_actual exCov_actual
    verifiedBudget concrete_banks_supply verifiedRoom

#print axioms origEx_eq
#print axioms origOrd_eq
#print axioms tailEx_eq
#print axioms tailOrd_eq
#print axioms actual_rank4_supplied
#print axioms actual_later_supplied
#print axioms nine_physical_grid_profiles
end Tokushige34.Grid
