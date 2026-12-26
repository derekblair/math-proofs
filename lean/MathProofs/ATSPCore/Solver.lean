import MathProofs.ATSPCore.Guesses

/-! A finite minimization for the structured tour problem. The value
semantics use finsets. Polynomial-space evaluation requires streaming
the generators instead of materializing these finsets. -/
noncomputable section
namespace ATSPCore
open Finset
open scoped Classical
variable {V I : Type} [Fintype V] [Fintype I]

def fixBudget (A : Finset I) (W : Finset (I × I)) (L : ℕ) :=
  A.card + W.card * (L+3)

def priceBranch (N : Network V I) (P : Parts V) (A : Finset I) (W : Finset (I × I))
    (B : Finset (V × V)) (L : ℕ) :=
  Word.best (settings V I (fixBudget A W L)) fun a =>
    if Locks P A W B L a.H a.r a.t then
      Hungarian.solve P.R P.U (edgeCost N P A a.H a.r a.t)
    else none

def priceCut (N : Network V I) (S : Finset V) (P : Parts V) (L k : ℕ) :=
  if P.Shape S L then
    Word.best (univ : Finset I).powerset fun A =>
      Word.best (smallSets (I × I) (A.card-1)) fun W =>
        Word.best (smallSets (V × V) W.card) fun B =>
          if Branch P A W B then
            Word.combine (priceBranch N P A W B L) (Packing.solve N P B P.exits.toList k)
          else none
  else none

def solve (N : Network V I) (S : Finset V) (L k : ℕ) :=
  let m := (univ \ S).card
  let h := (L+1)*m
  Word.best (range (m+1)) fun d =>
    Word.best (range (h+1-d)) fun s =>
      Word.best (cutsOf S d s) fun P => priceCut N S P L k

variable {P : Parts V} {A : Finset I} {W : Finset (I × I)} {B : Finset (V × V)}
  {N : Network V I} {S H : Finset V} {E : V → V → Prop} {D w : V → V → ℤ}
  {L k : ℕ} {r : V → Option I} {t : V → V}

omit [Fintype V] [Fintype I] in
lemma guard_iff (p : Prop) [Decidable p] (a : Option ℤ) (z : ℤ) :
    Word.Le (if p then a else none) z ↔ p ∧ Word.Le a z := by
  by_cases hp : p <;> simp [hp,Word.Le]

omit [Fintype V] in
lemma change_locks (l : Locks P A W B L H r t) (N : Network V I) (a : Fixed V I)
    (eq : a.H = H) (agree : ∀ x ∈ H, a.r x = r x ∧ a.t x = t x) :
    Locks P A W B L a.H a.r a.t ∧ edgeCost N P A a.H a.r a.t = edgeCost N P A H r t := by
  subst H
  refine ⟨⟨l.sub,l.size,?_,?_⟩,?_⟩
  · intro i hi
    obtain ⟨v,hv,e⟩ := l.paid _ hi
    exact ⟨v,hv,(agree _ hv).1.trans e⟩
  · intro e he
    obtain ⟨v,s,h⟩ := l.force _ he
    exact ⟨v,s.copy Subset.rfl agree,(agree _ s.inside).1.trans h⟩
  funext x y
  unfold edgeCost
  congr 1
  funext o
  by_cases h : x ∈ a.H
  · simp only [Eligible,(agree _ h).1,(agree _ h).2]
    congr 1
  simp [Eligible,h]

lemma branch_iff (sh : P.Shape S L) (hd : starts E S (L+1) = ∅) (c : ℤ) :
    Word.Le (priceBranch (N.overlay w S E D) P A W B L) c ↔
      Assigned (N.overlay w S E D) P A W B c := by
  rw [priceBranch,Word.le_best,matching_iff sh hd]
  simp only [guard_iff,Hungarian.correct (Parts.square sh)]
  constructor
  · rintro ⟨a,_,l,h⟩
    exact ⟨_,_,_,l,h⟩
  rintro ⟨K,r,t,l,h⟩
  obtain ⟨a,ha,eq,agree⟩ := settings_complete K r t l.size
  obtain ⟨l',e⟩ := change_locks l (N.overlay w S E D) a eq agree
  exact ⟨a,ha,l',by rw [e]; exact h⟩

lemma cut_iff (hd : starts E S (L+1) = ∅)
    (levels : (L+2) * (univ \ S).card ≤ 2^k) (z : ℤ) :
    Word.Le (priceCut (N.overlay w S E D) S P L k) z ↔
      P.Shape S L ∧ ∃ A W B, Branch P A W B ∧
        ∃ c d, Assigned (N.overlay w S E D) P A W B c ∧
          Routed (N.overlay w S E D) P B d ∧ c+d ≤ z := by
  rw [priceCut,guard_iff]
  apply and_congr_right
  intro sh
  have e : Word.Order P.exits P.exits.toList := ⟨nodup_toList _,by simp⟩
  have size : P.letters.card ≤ 2^k := by
    have := sh.spill
    rw [P.alphabet_size sh]
    rw [Nat.succ_mul] at levels
    omega
  simp only [Word.le_best,guard_iff,Word.le_combine,branch_iff sh hd]
  constructor
  · rintro ⟨A,_,W,_,B,_,br,c,d,a,b,h⟩
    exact ⟨A,W,B,br,c,d,a,(Packing.solve_iff _ _ _ e br.proper k size d).mp b,h⟩
  rintro ⟨A,W,B,br,c,d,a,b,h⟩
  exact ⟨A,mem_powerset.mpr (subset_univ _),W,small_complete _ br.small,
    B,small_complete _ br.few,br,c,d,a,(Packing.solve_iff _ _ _ e br.proper k size d).mpr b,h⟩

theorem solver_split (hd : starts E S (L+1) = ∅)
    (levels : (L+2) * (univ \ S).card ≤ 2^k) (z : ℤ) :
    Word.Le (solve (N.overlay w S E D) S L k) z ↔ SplitCost (N.overlay w S E D) S L z := by
  simp only [solve,Word.le_best,mem_range,cut_iff hd levels]
  constructor
  · rintro ⟨_,_,_,_,P,_,sh,A,W,B,br,h⟩
    exact ⟨P,A,W,B,sh,br,h⟩
  rintro ⟨P,A,W,B,sh,br,h⟩
  have := sh.spill
  exact ⟨_,Nat.lt_succ_of_le sh.paths,_,by omega,P,cuts_complete sh,sh,A,W,B,br,h⟩

variable [Nontrivial V]

theorem solver_correct (hd : starts E S (L+1) = ∅)
    (big : (L+1) * (univ \ S).card < S.card)
    (hw : (N.overlay w S E D).represents w)
    (levels : (L+2) * (univ \ S).card ≤ 2^k) (z : ℤ) :
    Word.Le (solve (N.overlay w S E D) S L k) z ↔
      ∃ τ : Equiv.Perm V, Tour τ ∧ tourCost w τ ≤ z :=
  (solver_split hd levels z).trans (split_exact hd big hw z)

theorem solver_recognized {b : ℕ} (he : N.recognize w L b univ = some S)
    (big : (L+1) * (univ \ S).card < S.card)
    (levels : (L+2) * (univ \ S).card ≤ 2^k) (z : ℤ) :
    Word.Le (solve (N.canonical w S) S L k) z ↔
      ∃ τ : Equiv.Perm V, Tour τ ∧ tourCost w τ ≤ z := by
  obtain ⟨_,_,hd,hv⟩ := N.success w he
  exact solver_correct hd big hv levels z

end ATSPCore
