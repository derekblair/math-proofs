import TraceMatrix
import LiteralPathTransport

open scoped BigOperators
namespace PositiveTraceRun
open GlobalGapWords LiteralWordRuns LiteralPathTransport

variable {Q A : Type*} [Fintype Q] [DecidableEq Q]

def pieces : (D : ℕ) → List A → (Fin D → List A) → (Fin D → List A) → List (List A)
  | 0,l,_,_ => [l]
  | d+1,l,b,g => l :: b 0 :: pieces d (g 0) (fun i => b i.succ) (fun i => g i.succ)

def seams : (D : ℕ) → (Fin D → Q × Q) → Q → List Q
  | 0,_,q => [q]
  | d+1,t,q => (t 0).1 :: (t 0).2 :: seams d (fun i => t i.succ) q

def finalVec (F : Finset Q) (q : Q) : ℕ := if q∈F then 1 else 0

/-- A positive fixed cap/gap factor and every positive block entry give a
literal run with exactly the requested block boundary pairs. -/
theorem exists_literal (δ : A → Matrix Q Q ℕ) (hBool : ∀ a s t, δ a s t ≤ 1)
    (F : Finset Q) (D : ℕ) (l : List A) (b g : Fin D → List A)
    (s : Q) (tr : TraceMatrix.Trace Q D)
    (hcap : 0 < TraceMatrix.fixedWeight D (word δ l s) (fun i => word δ (g i))
      (finalVec F) tr)
    (hblock : ∀ i, 0 < word δ (b i) (tr i).1 (tr i).2) :
    ∃ q ∈ F, Nonempty (Trace δ (pieces D l b g) s (seams D tr q) q) := by
  induction D generalizing l s with
  | zero =>
    obtain ⟨q,hl,hq⟩ := (TraceMatrix.fixedWeight_zero_pos _ _ _ _).mp hcap
    have hq' : q∈F := by by_contra hn; simp [finalVec,hn] at hq
    obtain ⟨p⟩ := (positive_iff_literal δ hBool l s q).mp hl
    exact ⟨q,hq',⟨Trace.cons p (Trace.nil q)⟩⟩
  | succ d ih =>
    obtain ⟨hl,hrest⟩ := (TraceMatrix.fixedWeight_succ_pos _ _ _ _ _).mp hcap
    obtain ⟨q,hq,⟨tail⟩⟩ := ih (g 0) (fun i => b i.succ) (fun i => g i.succ)
      (tr 0).2 (fun i => tr i.succ) hrest (fun i => hblock i.succ)
    obtain ⟨first⟩ := (positive_iff_literal δ hBool l s (tr 0).1).mp hl
    obtain ⟨mid⟩ := (positive_iff_literal δ hBool (b 0) (tr 0).1 (tr 0).2).mp (hblock 0)
    exact ⟨q,hq,⟨Trace.cons first (Trace.cons mid tail)⟩⟩

def initialVec (δ : A → Matrix Q Q ℕ) (I : Finset Q) (l : List A) (q : Q) : ℕ :=
  ∑ s ∈ I, word δ l s q

theorem initial_pos (δ : A → Matrix Q Q ℕ) (I : Finset Q) (l : List A) (q : Q)
    (h : 0 < initialVec δ I l q) : ∃ s∈I, 0 < word δ l s q := by
  by_contra! hn
  unfold initialVec at h
  have hz : ∑ s ∈ I, word δ l s q = 0 :=
    Finset.sum_eq_zero (fun s hs => Nat.le_zero.mp (hn s hs))
  omega

/-- Instantiates the positive TraceMatrix summand with true literal caps and
gaps. The result records all block boundary states, not just acceptance. -/
theorem positive_summand (δ : A → Matrix Q Q ℕ) (hBool : ∀ a s t, δ a s t ≤ 1)
    (I F : Finset Q) (D : ℕ) (l : List A) (b g : Fin (D+1) → List A)
    (tr : TraceMatrix.Trace Q (D+1))
    (hweight : 0 < TraceMatrix.fixedWeight (D+1) (initialVec δ I l)
      (fun i => word δ (g i)) (finalVec F) tr *
      ∏ i, word δ (b i) (tr i).1 (tr i).2) :
    ∃ s∈I, ∃ q∈F, ∃ p : ValidStates δ (pieces (D+1) l b g).flatten s q,
      observedSeams (pieces (D+1) l b g) p.val = seams (D+1) tr q := by
  have hc := Nat.pos_of_ne_zero (mul_ne_zero_iff.mp (Nat.ne_of_gt hweight)).1
  have hp := (Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp (Nat.ne_of_gt hweight)).2)
  obtain ⟨hl,ht⟩ := (TraceMatrix.fixedWeight_succ_pos _ _ _ _ _).mp hc
  obtain ⟨s,hs,hsp⟩ := initial_pos δ I l (tr 0).1 hl
  have hcap : 0 < TraceMatrix.fixedWeight (D+1) (word δ l s)
      (fun i => word δ (g i)) (finalVec F) tr :=
    (TraceMatrix.fixedWeight_succ_pos _ _ _ _ _).mpr ⟨hsp,ht⟩
  obtain ⟨q,hq,⟨P⟩⟩ := exists_literal δ hBool F _ l b g s tr hcap
    (fun i => Nat.pos_of_ne_zero (hp i (Finset.mem_univ i)))
  exact ⟨s,hs,q,hq,traceTo δ P,traceTo_observed δ P⟩

omit [Fintype Q] [DecidableEq Q] in
theorem seams_length (D : ℕ) (tr : TraceMatrix.Trace Q D) (q : Q) :
    (seams D tr q).length = 2*D+1 := by
  induction D with
  | zero => rfl
  | succ d ih =>
    simp only [seams,List.length_cons,ih]
    omega

omit [Fintype Q] [DecidableEq Q] in
theorem seams_first (D : ℕ) (tr : TraceMatrix.Trace Q D) (q : Q) (i : Fin D) :
    (seams D tr q)[2*i.val]'(by rw [seams_length]; omega) = (tr i).1 := by
  induction D with
  | zero => exact Fin.elim0 i
  | succ d ih =>
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      have e : 2*(i.succ.val) = 2*i.val+1+1 := by simp; omega
      simp only [seams,e,List.getElem_cons_succ]
      exact ih (fun j => tr j.succ) i

omit [Fintype Q] [DecidableEq Q] in
theorem seams_second (D : ℕ) (tr : TraceMatrix.Trace Q D) (q : Q) (i : Fin D) :
    (seams D tr q)[2*i.val+1]'(by rw [seams_length]; omega) = (tr i).2 := by
  induction D with
  | zero => exact Fin.elim0 i
  | succ d ih =>
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      have e : 2*(i.succ.val)+1 = (2*i.val+1)+1+1 := by simp; omega
      simp only [seams,e,List.getElem_cons_succ]
      exact ih (fun j => tr j.succ) i

def readPair {D : ℕ} (S : List Q) (h : S.length=2*D+1) (i : Fin D) : Q×Q :=
  (S[2*i.val]'(by omega),S[2*i.val+1]'(by omega))

omit [Fintype Q] [DecidableEq Q] in
theorem readPair_seams {D : ℕ} (tr : TraceMatrix.Trace Q D) (q : Q) (i : Fin D) :
    readPair (seams D tr q) (seams_length D tr q) i = tr i := by
  apply Prod.ext
  · exact seams_first D tr q i
  · exact seams_second D tr q i

/-- No literal accepting path with d crossing block seams implies that every
traced summand with d crossing pairs vanishes. -/
theorem crossing_zero (δ : A → Matrix Q Q ℕ) (hBool : ∀ a s t, δ a s t ≤ 1)
    (I F : Finset Q) (D d : ℕ) (l : List A) (b g : Fin (D+1) → List A)
    (sameClass : Q → Q → Prop) [DecidableRel sameClass]
    (hcap : ∀ (s : I) (t : F) (p : ValidStates δ (pieces (D+1) l b g).flatten s t)
      (h : (observedSeams (pieces (D+1) l b g) p.val).length=2*(D+1)+1),
      (TraceMatrix.crossingSet sameClass (fun i => readPair _ h i)).card < d)
    (tr : TraceMatrix.Trace Q (D+1)) (htr : d ≤ (TraceMatrix.crossingSet sameClass tr).card) :
    TraceMatrix.fixedWeight (D+1) (initialVec δ I l)
      (fun i => word δ (g i)) (finalVec F) tr *
      ∏ i, word δ (b i) (tr i).1 (tr i).2 = 0 := by
  by_contra hn
  obtain ⟨s,hs,t,ht,p,he⟩ := positive_summand δ hBool I F D l b g tr (Nat.pos_of_ne_zero hn)
  have hl := (congrArg List.length he).trans (seams_length _ tr t)
  have hx : (fun i => readPair (observedSeams (pieces (D+1) l b g) p.val) hl i) = tr := by
    funext i
    have aux : ∀ (L K : List Q) (h : L=K) (hl : L.length=2*(D+1)+1)
        (hk : K.length=2*(D+1)+1), readPair L hl i = readPair K hk i := by
      intro L K h hl hk
      subst K
      rfl
    exact (aux _ _ he _ _).trans (readPair_seams tr t i)
  have hc := hcap ⟨s,hs⟩ ⟨t,ht⟩ p hl
  rw [hx] at hc
  omega

#print axioms crossing_zero
#print axioms seams_first
#print axioms seams_second
#print axioms exists_literal
#print axioms positive_summand
end PositiveTraceRun
