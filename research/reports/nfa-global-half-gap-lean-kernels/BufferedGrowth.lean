import BufferedTraceIntegration

namespace BufferedGrowth
open GlobalGapWords GlobalGapMatrix GlobalGapPump
open WeightedBlockWords WeightedBlockPathTransport PositiveTraceRun TraceMatrix BufferedTraceIntegration
open LiteralRunCrossings
open scoped BigOperators Matrix
open Matrix

variable {A Q : Type*} [Fintype Q] [DecidableEq Q]

def B (δ : A → Matrix Q Q ℕ) (b : List A) (D : ℕ) (_ : Fin D) (x : ℕ) :=
  word δ (repeated b x)

def G (δ : A → Matrix Q Q ℕ) (v r : List A) (D : ℕ) (i : Fin D) :=
  word δ (gaps v r D i)

def literal (l b v r : List A) {D : ℕ} (x : Fin D → ℕ) :=
  (PositiveTraceRun.pieces D l (fun i => repeated b (x i)) (gaps v r D)).flatten

theorem word_pieces (δ : A → Matrix Q Q ℕ) (D : ℕ) (l : List A)
    (b g : Fin D → List A) :
    word δ (PositiveTraceRun.pieces D l b g).flatten =
      word δ l * alternatingProduct D (fun i => word δ (b i)) (fun i => word δ (g i)) := by
  induction D generalizing l with
  | zero => simp [PositiveTraceRun.pieces,alternatingProduct]
  | succ d ih =>
    simp only [PositiveTraceRun.pieces,List.flatten_cons,word_append,ih,alternatingProduct,mul_assoc]

theorem score_matrix (δ : A → Matrix Q Q ℕ) (I F : Finset Q) (D : ℕ)
    (l : List A) (b g : Fin D → List A) :
    score δ I F (PositiveTraceRun.pieces D l b g).flatten =
      initialVec δ I l ⬝ᵥ
        (alternatingProduct D (fun i => word δ (b i)) (fun i => word δ (g i)) *ᵥ finalVec F) := by
  let M := alternatingProduct D (fun i => word δ (b i)) (fun i => word δ (g i))
  have hI : initialVec δ I l = finalVec I ᵥ* word δ l := by
    funext t
    simp [initialVec,finalVec,Matrix.vecMul,dotProduct,ite_mul]
  have hf (W : Matrix Q Q ℕ) (s : Q) :
      (W *ᵥ finalVec F) s = ∑ t ∈ F, W s t := by
    simp [Matrix.mulVec,dotProduct,finalVec,mul_ite]
  rw [hI, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
  simp only [score,word_pieces]
  change (∑ s ∈ I, ∑ t ∈ F, (word δ l*M) s t) =
    finalVec I ⬝ᵥ ((word δ l*M) *ᵥ finalVec F)
  simp [dotProduct,finalVec,hf,ite_mul]

theorem profile_eq_score (δ : A → Matrix Q Q ℕ) (I F : Finset Q)
    (l b v r : List A) {D : ℕ} (x : Fin D → ℕ) :
    profileScore D (initialVec δ I l) (finalVec F) (G δ v r D) (B δ b D) x =
      score δ I F (literal l b v r x) := by
  exact (score_matrix δ I F D l (fun i => repeated b (x i)) (gaps v r D)).symm

theorem length_pieces (D : ℕ) (l : List A) (b g : Fin D → List A) :
    (PositiveTraceRun.pieces D l b g).flatten.length =
      l.length + (∑ i, (b i).length) + ∑ i, (g i).length := by
  induction D generalizing l with
  | zero => simp [PositiveTraceRun.pieces]
  | succ d ih =>
    simp only [PositiveTraceRun.pieces,List.flatten_cons,List.length_append,ih,Fin.sum_univ_succ]
    omega

def K (l b v r : List A) (d : ℕ) := l.length + v.length + r.length + d*b.length+1

theorem sparse_literal_length (l b v r : List A) {D d : ℕ} (x : Fin D → ℕ)
    (hx : (∑ i,x i) ≤ d*D) :
    (literal l b v r x).length+1 ≤ K l b v r d * (D+1) := by
  simp only [literal,length_pieces,length_repeated,← Finset.sum_mul]
  have hg : (∑ i : Fin D, (gaps v r D i).length) ≤ D*(v.length+r.length) := by
    have h : ∀ i : Fin D, (gaps v r D i).length ≤ v.length+r.length := by
      intro i
      unfold gaps
      split <;> simp
    exact (Finset.sum_le_sum (fun i _ => h i)).trans (by simp)
  have hh := Nat.mul_le_mul_right b.length hx
  unfold K
  rw [Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul]
  rw [Nat.mul_add] at hg
  have hdb : (d*D)*b.length=(d*b.length)*D := by ac_rfl
  have hv : D*v.length=v.length*D := Nat.mul_comm _ _
  have hr : D*r.length=r.length*D := Nat.mul_comm _ _
  omega

theorem stable_entries (δ : A → Matrix Q Q ℕ) (b : List A) (D : ℕ)
    (he : supportTag δ b*supportTag δ b=supportTag δ b) :
    ∀ i x p q, 0 < x → (0 < B δ b D i x p q ↔ 0 < B δ b D i 1 p q) := by
  intro i x p q hx
  have hTag : supportTag δ (repeated b x) = supportTag δ (repeated b 1) := by
    unfold supportTag
    rw [tag_repeated,tag_repeated,pow_one]
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hx)
    exact positive_pow _ he j
  exact GlobalGapShortening.Support.same_ofMatrix
    ((supportTag_eq δ _).symm.trans (hTag.trans (supportTag_eq δ _))) p q

theorem return_word (δ : A → Matrix Q Q ℕ) (p q : Q)
    (h : Relation.ReflTransGen (anyLabel δ) p q) : ∃ w, 0 < word δ w p q := by
  induction h with
  | refl => exact ⟨[],by simp [word]⟩
  | @tail y z walk edge ih =>
    obtain ⟨u,hu⟩ := ih
    obtain ⟨a,ha⟩ := edge
    exact ⟨u++[a],by rw [word_append]; exact (support_multiplication _ _ _ _).mpr ⟨y,hu,by simpa [word] using ha⟩⟩

theorem unit_when_trim (δ : A → Matrix Q Q ℕ) (I F : Finset Q)
    (d C : ℕ) (hglobal : ∀ w, score δ I F w ≤ C*(w.length+1)^d)
    (hacc : ∀ p, ∃ s∈I, ∃ u, 0 < word δ u s p)
    (hexit : ∀ p, ∃ t∈F, ∃ z, 0 < word δ z p t)
    (b : List A) (D : ℕ) :
    ∀ i x p q, 0 < x → backward δ p q → B δ b D i x p q ≤ 1 := by
  intro i x p q _ hb
  obtain ⟨s,hs,u,hu⟩ := hacc p
  obtain ⟨t,ht,z,hz⟩ := hexit p
  obtain ⟨v,hv⟩ := return_word δ q p hb
  exact unit_with_return δ I F d C hglobal s t p q hs ht u (repeated b x) v z hu hv hz

theorem degree_budget (δ : A → Matrix Q Q ℕ) (I F : Finset Q)
    (d C D : ℕ) (hd : 0 < d)
    (hglobal : ∀ w, score δ I F w ≤ C*(w.length+1)^d)
    (hacc : ∀ p, ∃ s∈I, ∃ u, 0 < word δ u s p)
    (hexit : ∀ p, ∃ t∈F, ∃ z, 0 < word δ z p t)
    (l b v r : List A) (he : supportTag δ b*supportTag δ b=supportTag δ b)
    (hzero : ∀ t : TraceMatrix.Trace Q D, d ≤ (crossingSet (backward δ) t).card →
      fixedWeight D (initialVec δ I l) (G δ v r D) (finalVec F) t *
        (∏ i, B δ b D i (D+1) (t i).1 (t i).2)=0) :
    score δ I F (literal l b v r (fun _ : Fin D => D+1)) ≤
      C*(K l b v r d)^d*d*(D+1)^(2*d-1) := by
  rw [← profile_eq_score]
  apply profileScore_le_degree_budget _ _ _ _ (backward δ)
    (stable_entries δ b D he) (unit_when_trim δ I F d C hglobal hacc hexit b D)
    d (C*(K l b v r d)^d) hd hzero
  intro x _ hx
  rw [profile_eq_score]
  have h := (hglobal (literal l b v r x)).trans
    (Nat.mul_le_mul_left C (Nat.pow_le_pow_left (sparse_literal_length l b v r x hx) d))
  simpa only [Nat.mul_pow,Nat.mul_assoc] using h

open SelectedWindowNotAll AcceptingCrossingCharge in
/-- Actual acceptance bound for the all-high word after heterogeneous trace
elimination from the original monochromatic window selection. -/
theorem all_high_from_selection (δ : A → Matrix Q Q ℕ) (hBool : ∀ a s t, δ a s t≤1)
    (I F : Finset Q) (w : List A) {k h d : ℕ} (hd : d+1 ≤ h) (C n : ℕ)
    (hglobal : ∀ w, score δ I F w ≤ C*(w.length+1)^(d+1))
    (hacc : ∀ p, ∃ s∈I, ∃ u, 0 < word δ u s p)
    (hexit : ∀ p, ∃ t∈F, ∃ z, 0 < word δ z p t)
    (marks : Fin k → BufferedWindows.Mark (supportTag δ) w)
    (selected : Fin h ↪o Fin k) (pool : Finset (Fin k))
    (hpool : ∀ i, selected i ∈ pool)
    (hgood : ∀ p : Accepted δ I F w, ((Finset.univ.map selected.toEmbedding) ∩
      crossed pool (cutLeft δ ∘ marks) (cutRight δ ∘ marks) p).card < d+1)
    (b v r : List A)
    (hpair : ∀ i j, i<j → ExtractedWindowPieces.HGap (supportTag δ v)
      (firstD δ hd marks selected i) (firstD δ hd marks selected j))
    (hlocal : ∀ i, (firstD δ hd marks selected i).color=supportTag δ b ∧
      supportTag δ (w.drop (firstD δ hd marks selected i).stop)=supportTag δ r)
    (hee : supportTag δ b*supportTag δ b=supportTag δ b)
    (hvv : supportTag δ v*supportTag δ v=supportTag δ v)
    (hev : supportTag δ b*supportTag δ v=supportTag δ v)
    (hve : supportTag δ v*supportTag δ b=supportTag δ v)
    (hlv : supportTag δ (w.take (firstD δ hd marks selected 0).start)*supportTag δ v=
       supportTag δ (w.take (firstD δ hd marks selected 0).start))
    (hvr : supportTag δ v*supportTag δ r=supportTag δ r) :
    let l := w.take (firstD δ hd marks selected 0).start
    score δ I F (literal l b v r (fun _ : Fin (n+1) => n+2)) ≤
      C*(K l b v r (d+1))^(d+1)*(d+1)*(n+2)^(2*(d+1)-1) := by
  let l := w.take (firstD δ hd marks selected 0).start
  let xs := List.replicate n (n+1)
  let P := (n+1)::xs
  let D := P.length
  have hlen : D=n+1 := by simp [D,P,xs]
  have he : ∀ i : Fin D, P.get i=D := by
    intro i
    have hP : P=List.replicate (n+1) (n+1) := rfl
    have hmem : P.get i ∈ List.replicate (n+1) (n+1) := by
      rw [← hP]
      exact List.get_mem P i
    exact (List.eq_of_mem_replicate hmem).trans hlen.symm
  have hB : (fun i : Fin D => word δ (blocks b P i)) =
      (fun i : Fin D => B δ b D i (D+1)) := by
    funext i
    exact congrArg (fun z : ℕ => word δ (repeated b (z+1))) (he i)
  have hz : ∀ t : TraceMatrix.Trace Q D, d+1 ≤ (crossingSet (backward δ) t).card →
      fixedWeight D (initialVec δ I l) (G δ v r D) (finalVec F) t *
        (∏ i, B δ b D i (D+1) (t i).1 (t i).2)=0 := by
    intro t ht
    have hf := buffered_crossing_zero δ hBool I F w hd marks selected pool hpool hgood
      b v r hpair hlocal hee hvv hev hve hlv hvr (n+1) xs t ht
    change fixedWeight D (initialVec δ I l) (G δ v r D) (finalVec F) t *
      (∏ i, (fun i : Fin D => word δ (blocks b P i)) i (t i).1 (t i).2)=0 at hf
    rw [hB] at hf
    exact hf
  have hb := degree_budget δ I F (d+1) C D (Nat.succ_pos d) hglobal hacc hexit l b v r hee hz
  rw [hlen] at hb
  exact hb

omit [Fintype Q] [DecidableEq Q] in
theorem high_literal_quadratic (l b v r : List A) (D : ℕ) (hb : b ≠ []) :
    D*D ≤ (literal l b v r (fun _ : Fin D => D+1)).length := by
  have hB : 1 ≤ b.length := by
    cases b with
    | nil => contradiction
    | cons => simp
  simp only [literal,length_pieces,length_repeated,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]
  have hD : D*D ≤ D*((D+1)*b.length) := by
    apply Nat.mul_le_mul_left
    have h : D+1 ≤ (D+1)*b.length := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left (D+1) hB
    exact (Nat.le_succ D).trans h
  omega

omit [Fintype Q] [DecidableEq Q] in
theorem high_literal_length_exact (l b v r : List A) (n : ℕ) :
    (literal l b v r (fun _ : Fin (n+1) => n+2)).length =
    l.length + r.length + n*v.length + (n+1)*((n+2)*b.length) := by
  have hv : ∀ i : Fin n, gaps v r (n+1) i.castSucc=v := by
    intro i
    have hn : i.val≠n := by have := i.isLt; omega
    simp [gaps,hn]
  have hr : gaps v r (n+1) (Fin.last n)=r := by simp [gaps]
  simp only [literal,length_pieces,length_repeated,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]
  rw [Fin.sum_univ_castSucc]
  simp only [hv,hr,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]
  omega

omit [Fintype Q] [DecidableEq Q] in
theorem uniform_literal_tag {M : Type*} [Monoid M] (f : A → M)
    (l b v r : List A) (n z : ℕ) (hz : 0 < z)
    (hee : tag f b*tag f b=tag f b) :
    tag f (literal l b v r (fun _ : Fin (n+1) => z)) =
      tag f l*tag f b*(tag f v*tag f b)^n*tag f r := by
  have hb : tag f (repeated b z)=tag f b := by
    rw [tag_repeated]
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hz)
    exact positive_pow _ hee j
  induction n generalizing l with
  | zero =>
    simp [literal,PositiveTraceRun.pieces,gaps,mul_assoc,tag]
    unfold tag at hb
    rw [hb]
  | succ n ih =>
    have h0 : gaps v r (n+1+1) 0=v := by simp [gaps]
    have ht : (fun i : Fin (n+1) => gaps v r (n+1+1) i.succ)=gaps v r (n+1) := by
      funext i
      simp [gaps]
    change tag f (l ++ (repeated b z ++ (PositiveTraceRun.pieces (n+1)
      (gaps v r (n+1+1) 0) (fun _ => repeated b z)
      (fun i => gaps v r (n+1+1) i.succ)).flatten)) = _
    rw [h0,ht,tag_append,tag_append,hb]
    change tag f l*(tag f b*(tag f (literal v b v r (fun _ : Fin (n+1) => z)))) = _
    rw [ih v,pow_succ']
    simp only [mul_assoc]

#print axioms uniform_literal_tag
#print axioms high_literal_length_exact
#print axioms high_literal_quadratic
#print axioms all_high_from_selection
#print axioms degree_budget
#print axioms profile_eq_score
#print axioms sparse_literal_length
#print axioms stable_entries
#print axioms unit_when_trim
end BufferedGrowth
