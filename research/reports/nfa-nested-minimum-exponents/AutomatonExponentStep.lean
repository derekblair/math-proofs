import OrdinaryDilation
import DilationEventually
import InflatedAllocations

namespace AutomatonExponentStep
open FiniteCountingProducts OrdinaryDilation PositiveBlockWords
open NfaDilationPowers DilationEventually InflatedAllocations
open scoped BigOperators

variable {Q A : Type*} [Fintype Q] [DecidableEq Q]

/-- Exact-length minimum positive score has the stated power order. This
definition makes eventual occupancy part of the upper branch. -/
def Grade {A : Type*} (runScore : List A → ℕ) (α : ℝ) : Prop :=
  ∃ M : ℕ, ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ m ≥ M,
    (∃ w, w.length=m ∧ 0 < runScore w ∧ (runScore w:ℝ)  ≤  C*(m:ℝ)^α) ∧
    (∀ w, w.length=m → 0 < runScore w → c*(m:ℝ)^α  ≤  (runScore w:ℝ))

def ScoreAt {A : Type*} (S : List A → ℕ) (m k : ℕ) :=
  0 < k ∧ ∃ w, w.length=m ∧ S w=k

def Occupied {A : Type*} (S : List A → ℕ) (m : ℕ) :=
  ∃ k, ScoreAt S m k

noncomputable def minCount {A : Type*} (S : List A → ℕ) (m : ℕ) : ℕ := by
  classical
  exact if h : Occupied S m then Nat.find h else 0

theorem min_spec {A : Type*} (S : List A → ℕ) (m : ℕ) (h : Occupied S m) :
    ScoreAt S m (minCount S m) := by
  classical
  unfold minCount
  exact (dite_eq_left h).symm ▸ Nat.find_spec h

theorem min_le {A : Type*} (S : List A → ℕ) {m k : ℕ} (h : ScoreAt S m k) :
    minCount S m ≤ k := by
  classical
  have h₀ : Occupied S m := ⟨k,h⟩
  unfold minCount
  rw [dite_eq_left h₀]
  exact Nat.find_min' h₀ h

set_option maxHeartbeats 1500000 in
/-- This exponent step refers to the actual finite transition matrices with
both deterministic gates. No syntactically invalid inflated word can
provide a cheaper positive score. -/
theorem step (M : A → Counts Q) (I F : Finset Q) {α : ℝ} (hα : 1 < α)
    (hbase : Grade (fun w => total (word M w) I F) α) :
    Grade (score M I F) (gamma α) := by
  let S := fun w => total (word M w) I F
  let f := fun m => (minCount S m : ℝ)
  obtain ⟨B,c,C,hc,hC,hbase⟩ := hbase
  have hupper (m : ℕ) (hm : B ≤ m) : Occupied S m ∧ f m  ≤  C*(m:ℝ)^α := by
    obtain ⟨w,hw,hp,hl⟩ := (hbase m hm).1
    have hx : ScoreAt S m (S w) := ⟨hp,w,hw,rfl⟩
    have hx' : f m ≤ (S w:ℝ) := by
      change (minCount S m:ℝ) ≤ (S w:ℝ)
      exact_mod_cast min_le S hx
    exact ⟨⟨S w,hx⟩,hx'.trans hl⟩
  have hsmall (m : ℕ) (hm : Occupied S m) : 1 ≤ f m := by
    have ht := (min_spec S m hm).1
    change (1:ℝ) ≤ (minCount S m:ℝ)
    exact_mod_cast ht
  have hlower (m : ℕ) (hm : B ≤ m) (ho : Occupied S m) : c*(m:ℝ)^α ≤ f m := by
    obtain ⟨hp,w,hw,hs⟩ := min_spec S m ho
    have hpw : 0 < S w := by rwa [hs]
    have ht := (hbase m hm).2 w hw hpw
    change _ ≤ (minCount S m:ℝ)
    rwa [← hs]
  obtain ⟨N,hN⟩ := eventual_upper hα.le hC f (Occupied S) B hupper
  obtain ⟨a,ha,hA⟩ := all_occupied_lower hα.le hc f (Occupied S) B hsmall hlower
  refine ⟨max N 1,a,C+15,ha,by positivity,?_⟩
  intro n hn
  constructor
  · obtain ⟨m,s,hm,ho,hs,hns,hcst⟩ := hN n ((le_max_left _ _).trans hn)
    obtain ⟨hp,w,hw,hscore⟩ := min_spec S m ho
    obtain ⟨bs,_,hdec,hlen,hsq⟩ := allocation_word_real w hw s hs hns
    have hsk : bs.map Prod.snd=w := (decoded_inflate bs).symm.trans hdec
    have hb : 0 < S w := by rwa [hscore]
    refine ⟨inflate bs,hlen,?_,?_⟩
    · rw [score_on_blocks,hsk,ite_eq_left hb]
      exact Nat.lt_of_lt_of_le hb (Nat.le_add_right _ _)
    · rw [score_on_blocks,hsk,ite_eq_left hb,Nat.cast_add,← squareCost_eq_map,hsq]
      change (S w:ℝ)+(∑ i,(s i:ℝ)^2)  ≤  _
      rw [hscore]
      exact hcst
  · intro v hv hp
    have hvshape : endPhase v .cut=.cut := by
      by_contra h
      rw [exact_score,ite_eq_right h] at hp
      omega
    obtain ⟨bs,rfl⟩ := (gate_iff v).1.mp hvshape
    have hs : 0  <  S (bs.map Prod.snd) := by
      by_contra h
      rw [score_on_blocks,ite_eq_right h] at hp
      omega
    let m := (bs.map Prod.snd).length
    have hm : 0 < m := by
      by_contra hh
      have hz : bs=[] := List.length_eq_zero_iff.mp (by
        have hnz : m=0 := by omega
        simpa [m] using hnz)
      have hposn : 1 ≤ n := (le_max_right _ _).trans hn
      subst bs
      simp [inflate] at hv
      omega
    obtain ⟨s,_,hL,hSquare⟩ := unpack_real bs
    have ho : ScoreAt S m (S (bs.map Prod.snd)) :=
      ⟨hs,bs.map Prod.snd,rfl,rfl⟩
    have hex : Occupied S m := ⟨_,ho⟩
    have hcst := hA n m s hm hex (hL.symm.trans hv)
    rw [score_on_blocks,ite_eq_left hs,Nat.cast_add,hSquare]
    have hmin : f m ≤ (S (bs.map Prod.snd):ℝ) := by
      change (minCount S m:ℝ) ≤ (S (bs.map Prod.snd):ℝ)
      exact_mod_cast min_le S ho
    exact hcst.trans (by linarith)

#print axioms step
end AutomatonExponentStep
