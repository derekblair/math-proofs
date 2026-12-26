import Mathlib.Tactic
open Finset
namespace GraphClassRows
variable {n k : ℕ}
def indicator (P : Prop) [Decidable P] : ℕ := if P then 1 else 0
def classCount (C : Fin n → Fin k) (i : Fin k) : ℕ :=
  ∑ x, indicator (C x=i)
def d (A : Fin n → Fin n → Bool) (x : Fin n) : ℕ :=
  ∑ v, indicator (A x v=true)
def arcCount (A : Fin n → Fin n → Bool) (C : Fin n → Fin k) (i j : Fin k) : ℕ :=
  ∑ x, ∑ v, indicator (C x=i) * indicator (C v=j) * indicator (A x v=true)
theorem classIndicatorSum (C : Fin n → Fin k) (v : Fin n) :
    ∑ j : Fin k, indicator (C v=j)=1 := by
  unfold indicator
  simp
theorem totalClass (C : Fin n → Fin k) :
    ∑ i, classCount C i = n := by
  unfold classCount
  rw [Finset.sum_comm]
  simp_rw [classIndicatorSum]
  simp
theorem arcSymm (A : Fin n → Fin n → Bool) (C : Fin n → Fin k)
    (h : ∀ x v, A x v=A v x) (i j : Fin k) :
    arcCount A C i j=arcCount A C j i := by
  unfold arcCount
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro v _
  rw [h v x]
  ac_rfl
theorem arcRowCount (A : Fin n → Fin n → Bool) (C : Fin n → Fin k)
    (i : Fin k) : ∑ j, arcCount A C i j =
       ∑ x, indicator (C x=i) * d A x := by
  unfold arcCount d
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_comm]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  simp_rw [mul_comm (indicator (C x=i)) (indicator (C v=_)), mul_assoc,
    ← Finset.sum_mul, classIndicatorSum, one_mul]
theorem rowDegree (A : Fin n → Fin n → Bool) (C : Fin n → Fin k)
    (K : Fin k → ℕ) (hdeg : ∀ x, d A x=K (C x)) (i : Fin k) :
    ∑ j, arcCount A C i j=K i*classCount C i := by
  rw [arcRowCount]
  unfold classCount
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [hdeg]
  by_cases h : C x=i
  · simp [indicator,h]
  · simp [indicator,h]
#print axioms totalClass
#print axioms arcSymm
#print axioms rowDegree
end GraphClassRows

namespace GraphClassRows
variable {n k : ℕ}
def pairCount (S : Fin n → Bool) (L R : Fin n → Fin k) (a b : Fin k) : ℕ :=
  ∑ x, indicator (S x=true) * indicator (min (L x) (R x)=a) * indicator (max (L x) (R x)=b)
theorem sortedMultiplicity (x y a : Fin k) :
    indicator (min x y=a)+indicator (max x y=a)=indicator (x=a)+indicator (y=a) := by
  rcases le_total x y with h|h
  · simp [min_eq_left h,max_eq_right h]
  · simp [min_eq_right h,max_eq_left h,Nat.add_comm]
theorem sumPairWeighted (S : Fin n → Bool) (L R : Fin n → Fin k) (w : Fin k → Fin k → ℕ) :
    (∑ a, ∑ b, pairCount S L R a b * w a b) =
    ∑ x, indicator (S x=true) * w (min (L x) (R x)) (max (L x) (R x)) := by
  unfold pairCount
  simp_rw [Finset.sum_mul]
  calc
    _ = ∑ a : Fin k, ∑ x : Fin n, ∑ b : Fin k,
         indicator (S x=true) * indicator (min (L x) (R x)=a) * indicator (max (L x) (R x)=b) * w a b := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_eq_single (min (L x) (R x))]
      · rw [Finset.sum_eq_single (max (L x) (R x))]
        · simp [indicator]
        · intro b _ hb
          have hh : max (L x) (R x) ≠ b := Ne.symm hb
          simp [indicator, hh]
        · simp
      · intro a _ ha
        have hh : min (L x) (R x) ≠ a := Ne.symm ha
        simp [indicator, hh]
      · simp
theorem abstractPairTotal (S : Fin n → Bool) (L R : Fin n → Fin k) :
    ∑ a, ∑ b, pairCount S L R a b = ∑ x, indicator (S x=true) := by
  simpa using sumPairWeighted S L R (fun _ _ => 1)
theorem abstractPairMarginal (S : Fin n → Bool) (L R : Fin n → Fin k) (a : Fin k) :
    (∑ i, ∑ j, pairCount S L R i j * (indicator (i=a)+indicator (j=a))) =
    ∑ x, indicator (S x=true) * (indicator (L x=a)+indicator (R x=a)) := by
  rw [sumPairWeighted]
  simp_rw [sortedMultiplicity]
#print axioms sumPairWeighted
#print axioms abstractPairTotal
#print axioms abstractPairMarginal
end GraphClassRows

namespace GraphClassRows
variable {n k : ℕ}
def selectedArc (A : Fin n → Fin n → Bool) (C : Fin n → Fin k)
    (S : Fin n → Bool) (a : Fin k) : ℕ :=
  ∑ x, indicator (S x=true) * (∑ v, indicator (A x v=true) * indicator (C v=a))
theorem endpointArc (A : Fin n → Fin n → Bool) (C : Fin n → Fin k)
    (x l r : Fin n) (a : Fin k) (hne : l ≠ r)
    (h : ∀ v, A x v=true ↔ v=l ∨ v=r) :
    (∑ v, indicator (A x v=true) * indicator (C v=a)) =
      indicator (C l=a)+indicator (C r=a) := by
  have hpoint (v : Fin n) : indicator (A x v=true) =
      indicator (v=l)+indicator (v=r) := by
    by_cases hl : v=l <;> by_cases hr : v=r
    · exact (hne (hl.symm.trans hr)).elim
    · subst v
      have hv : A x l=true := (h l).2 (Or.inl rfl)
      simp [indicator, hv, hne]
    · subst v
      have hv : A x r=true := (h r).2 (Or.inr rfl)
      simp [indicator, hv, Ne.symm hne]
    · have hv : ¬ A x v=true := fun ht => (h v).1 ht |>.elim hl hr
      simp [indicator, hv, hl, hr]
  simp_rw [hpoint, Nat.add_mul, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_eq_single l]
    · simp [indicator]
    · intro v _ hv
      simp [indicator, hv]
    · simp
  · rw [Finset.sum_eq_single r]
    · simp [indicator]
    · intro v _ hv
      simp [indicator, hv]
    · simp
theorem actualPairMarginal (A : Fin n → Fin n → Bool) (C : Fin n → Fin k)
    (S : Fin n → Bool) (L R : Fin n → Fin n)
    (h : ∀ x, S x=true → L x ≠ R x ∧ ∀ v, A x v=true ↔ v=L x ∨ v=R x)
    (a : Fin k) :
    (∑ i, ∑ j, pairCount S (C ∘ L) (C ∘ R) i j * (indicator (i=a)+indicator (j=a))) =
    selectedArc A C S a := by
  rw [abstractPairMarginal]
  unfold selectedArc
  apply Finset.sum_congr rfl
  intro x _
  by_cases hs : S x=true
  · obtain ⟨hne,ha⟩ := h x hs
    rw [endpointArc A C x (L x) (R x) a hne ha]
    rfl
  · simp [indicator, hs]
#print axioms endpointArc
#print axioms actualPairMarginal
end GraphClassRows

namespace GraphClassRows
variable {n k : ℕ}
theorem degreeTwoEndpoints (A : Fin n → Fin n → Bool) (x : Fin n)
    (hd : d A x=2) :
    ∃ l r : Fin n, l≠r ∧ ∀ v, A x v=true ↔ v=l ∨ v=r := by
  classical
  let N : Finset (Fin n) := Finset.univ.filter (fun v => A x v=true)
  have hc : N.card=2 := by
    have hh : d A x=N.card := by
      unfold d indicator N
      rw [←Finset.sum_filter]
      simp
    omega
  obtain ⟨l,r,hne,hr⟩ := Finset.card_eq_two.mp hc
  refine ⟨l,r,hne,?_⟩
  intro v
  have hm : v∈N ↔ A x v=true := by simp [N]
  rw [hr] at hm
  simpa using hm.symm
theorem degreeTwoEndpointMaps (A : Fin n → Fin n → Bool) (S : Fin n → Bool)
    (h : ∀ x, S x=true → d A x=2) :
    ∃ L R : Fin n → Fin n, ∀ x, S x=true →
      L x≠R x ∧ ∀ v, A x v=true ↔ v=L x ∨ v=R x := by
  classical
  have hex (x : Fin n) : ∃ l r : Fin n, S x=true →
      l≠r ∧ ∀ v, A x v=true ↔ v=l ∨ v=r := by
    by_cases hs : S x=true
    · obtain ⟨l,r,hh⟩ := degreeTwoEndpoints A x (h x hs)
      exact ⟨l,r,fun _ => hh⟩
    · exact ⟨x,x,fun ht => (hs ht).elim⟩
  choose L R hh using hex
  exact ⟨L,R,hh⟩
#print axioms degreeTwoEndpoints
#print axioms degreeTwoEndpointMaps
end GraphClassRows

namespace GraphClassRows
variable {n : ℕ}
def edgeLabel (x y : Fin n) : Fin n × Fin n := (min x y, max x y)
theorem edgeLabelEq (a b c d : Fin n) (h : edgeLabel a b=edgeLabel c d) :
    (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  rcases le_total a b with hab|hba <;> rcases le_total c d with hcd|hdc
  · left
    simpa [edgeLabel,min_eq_left hab,max_eq_right hab,min_eq_left hcd,max_eq_right hcd] using h
  · right
    simpa [edgeLabel,min_eq_left hab,max_eq_right hab,min_eq_right hdc,max_eq_left hdc] using h
  · right
    have hh : b=c ∧ a=d := by
      simpa [edgeLabel,min_eq_right hba,max_eq_left hba,min_eq_left hcd,max_eq_right hcd] using h
    exact ⟨hh.2,hh.1⟩
  · left
    have hh : b=d ∧ a=c := by
      simpa [edgeLabel,min_eq_right hba,max_eq_left hba,min_eq_right hdc,max_eq_left hdc] using h
    exact ⟨hh.2,hh.1⟩
theorem predecessorInjective (P : Fin n → Fin n) (D : Fin n → ℕ)
    (W : Finset (Fin n)) (h : ∀ x, x ∉ W → D (P x)<D x) :
    Set.InjOn (fun x => edgeLabel x (P x)) (↑(Finset.univ \ W) : Set (Fin n)) := by
  intro x hx y hy he
  have hx' : x∉W := (Finset.mem_sdiff.mp hx).2
  have hy' : y∉W := (Finset.mem_sdiff.mp hy).2
  rcases edgeLabelEq x (P x) y (P y) he with hs|hs
  · exact hs.1
  · have h1 := h x hx'
    have h2 := h y hy'
    rw [←hs.1, ←hs.2] at h2
    omega
#print axioms edgeLabelEq
#print axioms predecessorInjective
end GraphClassRows

namespace GraphClassRows
variable {n : ℕ}
theorem inducedEdgeBound (E : Finset (Fin n × Fin n)) (W : Finset (Fin n))
    (P : Fin n → Fin n) (D : Fin n → ℕ)
    (h : ∀ x, x∉W → D (P x)<D x)
    (hE : ∀ x, x∉W → edgeLabel x (P x) ∈ E) :
    (E.filter (fun e => e.1∈W ∧ e.2∈W)).card + (n-W.card) ≤ E.card := by
  classical
  let O : Finset (Fin n) := Finset.univ \ W
  let J := O.image (fun x => edgeLabel x (P x))
  have hJ : J.card=O.card := Finset.card_image_of_injOn (predecessorInjective P D W h)
  have hc : O.card=n-W.card := by simp [O,Finset.card_sdiff]
  have hsub : J⊆E := by
    intro e he
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp he
    exact hE x (Finset.mem_sdiff.mp hx).2
  have hdis : Disjoint (E.filter (fun e => e.1∈W ∧ e.2∈W)) J := by
    rw [Finset.disjoint_left]
    intro e he hj
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hj
    have hW := (Finset.mem_filter.mp he).2
    rcases le_total x (P x) with hh|hh
    · exact (Finset.mem_sdiff.mp hx).2 (by simpa [edgeLabel,min_eq_left hh] using hW.1)
    · exact (Finset.mem_sdiff.mp hx).2 (by simpa [edgeLabel,max_eq_left hh] using hW.2)
  have hUnion : (E.filter (fun e => e.1∈W ∧ e.2∈W)) ∪ J ⊆ E :=
    Finset.union_subset (Finset.filter_subset _ _) hsub
  have hcard := Finset.card_le_card hUnion
  rw [Finset.card_union_of_disjoint hdis, hJ, hc] at hcard
  exact hcard
#print axioms inducedEdgeBound
end GraphClassRows

namespace GraphClassRows
variable {n : ℕ}
theorem inducedCycleRow (E : Finset (Fin n × Fin n)) (W : Finset (Fin n))
    (P : Fin n → Fin n) (D : Fin n → ℕ) (m : ℕ)
    (h : ∀ x, x∉W → D (P x)<D x)
    (hE : ∀ x, x∉W → edgeLabel x (P x) ∈ E)
    (hm : E.card+2=n+m) :
    ((E.filter (fun e => e.1∈W ∧ e.2∈W)).card : ℤ) - W.card ≤ (m : ℤ)-2 := by
  have hc := inducedEdgeBound E W P D h hE
  have hw : W.card≤n := by
    simpa using Finset.card_le_card (Finset.subset_univ W)
  omega
#print axioms inducedCycleRow
end GraphClassRows

namespace GraphClassRows
variable {n : ℕ}
def toW (E : Finset (Fin n × Fin n)) (W : Finset (Fin n)) :
    ℕ → Fin n → Prop
  | 0,x => x∈W
  | r+1,x => ∃ y, edgeLabel x y∈E ∧ toW E W r y
theorem pathToW (E : Finset (Fin n × Fin n)) (W : Finset (Fin n))
    (x root : Fin n) (hr : root∈W)
    (h : Relation.ReflTransGen (fun a b => edgeLabel a b∈E) x root) :
    ∃ r, toW E W r x := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0,hr⟩
  | @head a c he _ ih =>
    obtain ⟨r,hp⟩ := ih
    exact ⟨r+1,c,he,hp⟩
theorem connectedPredecessors (E : Finset (Fin n × Fin n)) (W : Finset (Fin n))
    (hw : W.Nonempty)
    (hconn : ∀ a b, Relation.ReflTransGen (fun a b => edgeLabel a b∈E) a b) :
    ∃ (P : Fin n → Fin n) (D : Fin n → ℕ),
      (∀ x, x∉W → D (P x)<D x) ∧ (∀ x, x∉W → edgeLabel x (P x) ∈ E) := by
  classical
  obtain ⟨root,hr⟩ := hw
  have hpath (x : Fin n) : ∃ r, toW E W r x := pathToW E W x root hr (hconn x root)
  let D (x : Fin n) := Nat.find (hpath x)
  have hspec (x : Fin n) : toW E W (D x) x := Nat.find_spec (hpath x)
  have hex (x : Fin n) : ∃ y, x∉W → D y<D x ∧ edgeLabel x y∈E := by
    by_cases hx : x∈W
    · exact ⟨x,fun hn => (hn hx).elim⟩
    · have hp := hspec x
      cases hd : D x with
      | zero =>
        rw [hd] at hp
        exact (hx hp).elim
      | succ r =>
        rw [hd] at hp
        obtain ⟨y,he,hy⟩ := hp
        have hmin : D y≤r := Nat.find_min' (hpath y) hy
        exact ⟨y,fun _ => ⟨by omega,he⟩⟩
  choose P hp using hex
  exact ⟨P,D,fun x hx => (hp x hx).1,fun x hx => (hp x hx).2⟩
theorem connectedCycleRow (E : Finset (Fin n × Fin n)) (W : Finset (Fin n))
    (m : ℕ) (hw : W.Nonempty)
    (hconn : ∀ a b, Relation.ReflTransGen (fun a b => edgeLabel a b∈E) a b)
    (hm : E.card+2=n+m) :
    ((E.filter (fun e => e.1∈W ∧ e.2∈W)).card : ℤ) - W.card ≤ (m : ℤ)-2 := by
  obtain ⟨P,D,h,hE⟩ := connectedPredecessors E W hw hconn
  exact inducedCycleRow E W P D m h hE hm
#print axioms connectedPredecessors
#print axioms connectedCycleRow
end GraphClassRows

namespace GraphClassRows
variable {n k q : ℕ}
theorem labelIndicator (C : Fin n → Fin k) (K : Fin k → Fin q)
    (v : Fin n) (a : Fin q) :
    ∑ j, indicator (C v=j)*indicator (K j=a) = indicator (K (C v)=a) := by
  rw [Finset.sum_eq_single (C v)]
  · simp [indicator]
  · intro j _ hj
    simp [indicator,Ne.symm hj]
  · simp
theorem selectedArcByClass (A : Fin n → Fin n → Bool) (C : Fin n → Fin k)
    (K : Fin k → Fin q) (i : Fin k) (S : Fin n → Bool)
    (hS : ∀ x, S x=true ↔ C x=i) (a : Fin q) :
    selectedArc A (K ∘ C) S a =
      ∑ j, arcCount A C i j * indicator (K j=a) := by
  unfold selectedArc arcCount
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  calc
    _ = (indicator (C x=i) * indicator (A x v=true)) *
          (∑ j, indicator (C v=j)*indicator (K j=a)) := by
      rw [labelIndicator,show indicator (S x=true)=indicator (C x=i) by simp [indicator,hS]]
      simp only [Function.comp_apply]
      ring
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
#print axioms selectedArcByClass
end GraphClassRows

namespace GraphClassRows
variable {n k q : ℕ}
theorem degreeTwoClassMarginals (A : Fin n → Fin n → Bool) (C : Fin n → Fin k)
    (K : Fin k → Fin q) (i : Fin k) (S : Fin n → Bool)
    (hS : ∀ x, S x=true ↔ C x=i)
    (hDeg : ∀ x, S x=true → d A x=2) :
    ∃ L R : Fin n → Fin n,
      (∑ a, ∑ b, pairCount S ((K ∘ C) ∘ L) ((K ∘ C) ∘ R) a b)=classCount C i ∧
      ∀ a, (∑ u, ∑ v, pairCount S ((K ∘ C) ∘ L) ((K ∘ C) ∘ R) u v *
        (indicator (u=a)+indicator (v=a))) =
        ∑ j, arcCount A C i j * indicator (K j=a) := by
  obtain ⟨L,R,hh⟩ := degreeTwoEndpointMaps A S hDeg
  refine ⟨L,R,?_,?_⟩
  · rw [abstractPairTotal]
    unfold classCount
    simp_rw [show ∀ x, indicator (S x=true)=indicator (C x=i) from fun x => by simp [indicator,hS]]
  · intro a
    rw [actualPairMarginal A (K ∘ C) S L R hh, selectedArcByClass A C K i S hS]
#print axioms degreeTwoClassMarginals
end GraphClassRows

namespace GraphClassRows
variable {n q : ℕ}
theorem endpointWeighted (A : Fin n → Fin n → Bool) (w : Fin n → ℕ)
    (x l r : Fin n) (hne : l ≠ r)
    (h : ∀ v, A x v=true ↔ v=l ∨ v=r) :
    (∑ v, indicator (A x v=true)*w v)=w l+w r := by
  have hpoint (v : Fin n) : indicator (A x v=true) =
      indicator (v=l)+indicator (v=r) := by
    by_cases hl : v=l <;> by_cases hr : v=r
    · exact (hne (hl.symm.trans hr)).elim
    · subst v
      have hv : A x l=true := (h l).2 (Or.inl rfl)
      simp [indicator, hv, hne]
    · subst v
      have hv : A x r=true := (h r).2 (Or.inr rfl)
      simp [indicator, hv, Ne.symm hne]
    · have hv : ¬ A x v=true := fun ht => (h v).1 ht |>.elim hl hr
      simp [indicator, hv, hl, hr]
  simp_rw [hpoint, Nat.add_mul, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_eq_single l]
    · simp [indicator]
    · intro v _ hv
      simp [indicator,hv]
    · simp
  · rw [Finset.sum_eq_single r]
    · simp [indicator]
    · intro v _ hv
      simp [indicator,hv]
    · simp
theorem inadmissiblePairZero (A : Fin n → Fin n → Bool) (C : Fin n → Fin q)
    (S : Fin n → Bool) (L R : Fin n → Fin n) (need : ℕ)
    (h : ∀ x, S x=true → L x≠R x ∧ ∀ v, A x v=true ↔ v=L x ∨ v=R x)
    (hneed : ∀ x, S x=true → need≤∑ v, indicator (A x v=true)*(C v).val)
    (a b : Fin q) (hab : a.val + b.val < need) :
    pairCount S (C ∘ L) (C ∘ R) a b=0 := by
  unfold pairCount
  apply Finset.sum_eq_zero
  intro x _
  by_cases hs : S x=true
  · obtain ⟨hne,ha⟩ := h x hs
    have hw := hneed x hs
    rw [endpointWeighted A (fun v => (C v).val) x (L x) (R x) hne ha] at hw
    by_cases hmin : min (C (L x)) (C (R x))=a
    · by_cases hmax : max (C (L x)) (C (R x))=b
      · exfalso
        rcases le_total (C (L x)) (C (R x)) with hh|hh
        · rw [min_eq_left hh] at hmin
          rw [max_eq_right hh] at hmax
          rw [hmin,hmax] at hw
          omega
        · rw [min_eq_right hh] at hmin
          rw [max_eq_left hh] at hmax
          rw [hmin,hmax] at hw
          omega
      · simp [indicator, hmax]
    · simp [indicator,hmin]
  · simp [indicator,hs]
#print axioms endpointWeighted
#print axioms inadmissiblePairZero
end GraphClassRows

namespace GraphClassRows
variable {n q : ℕ}
theorem reversedPairZero (S : Fin n → Bool) (L R : Fin n → Fin q)
    (a b : Fin q) (hab : b < a) : pairCount S L R a b=0 := by
  unfold pairCount
  apply Finset.sum_eq_zero
  intro x _
  by_cases hmin : min (L x) (R x)=a
  · by_cases hmax : max (L x) (R x)=b
    · have hh : min (L x) (R x) ≤ max (L x) (R x) :=
        le_trans (min_le_left _ _) (le_max_left _ _)
      rw [hmin,hmax] at hh
      exact (not_lt_of_ge hh hab).elim
    · simp [indicator,hmax]
  · simp [indicator,hmin]
theorem zeroLabelPair (S : Fin n → Bool) (L R : Fin n → Fin q)
    (hpos : ∀ x, S x=true → 0<(L x).val ∧ 0<(R x).val)
    (a b : Fin q) (ha : a.val=0) : pairCount S L R a b=0 := by
  unfold pairCount
  apply Finset.sum_eq_zero
  intro x _
  by_cases hx : S x=true
  · obtain ⟨hl,hr⟩ := hpos x hx
    have hn : min (L x) (R x) ≠ a := by
      intro hm
      rcases le_total (L x) (R x) with h|h
      · rw [min_eq_left h] at hm
        rw [hm,ha] at hl
        omega
      · rw [min_eq_right h] at hm
        rw [hm,ha] at hr
        omega
    simp [indicator,hn]
  · simp [indicator,hx]
#print axioms reversedPairZero
#print axioms zeroLabelPair
end GraphClassRows
namespace GraphClassRows
variable {n k : ℕ}
theorem weightedIndicator (C : Fin n → Fin k) (K : Fin k → ℕ) (v : Fin n) :
    ∑ j, indicator (C v=j) * K j = K (C v) := by
  unfold indicator
  simp
theorem weightedArcRow (A : Fin n → Fin n → Bool) (C : Fin n → Fin k)
    (K : Fin k → ℕ) (i : Fin k) :
    ∑ j, arcCount A C i j * K j =
      ∑ x, indicator (C x=i) * (∑ v, indicator (A x v=true) * K (C v)) := by
  unfold arcCount
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  calc
    (∑ j, indicator (C x=i) * indicator (C v=j) * indicator (A x v=true) * K j) =
       (∑ j, indicator (C v=j) * K j) * (indicator (C x=i) * indicator (A x v=true)) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = _ := by rw [weightedIndicator]; ring
theorem weightedNeed (A : Fin n → Fin n → Bool) (C : Fin n → Fin k)
    (K : Fin k → ℕ) (i : Fin k) (need : ℕ)
    (h : ∀ x, C x=i → need ≤ ∑ v, indicator (A x v=true) * K (C v)) :
    need * classCount C i ≤ ∑ j, arcCount A C i j * K j := by
  rw [weightedArcRow]
  unfold classCount
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  by_cases hx : C x=i
  · simpa [indicator,hx] using h x hx
  · simp [indicator,hx]
theorem arcCapacity (A : Fin n → Fin n → Bool) (C : Fin n → Fin k) (i j : Fin k) :
    arcCount A C i j ≤ classCount C i * classCount C j := by
  unfold arcCount classCount
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro v _
  have h : indicator (A x v=true) ≤ 1 := by unfold indicator; split <;> omega
  calc
    indicator (C x=i) * indicator (C v=j) * indicator (A x v=true) ≤
        indicator (C x=i) * indicator (C v=j) * 1 := Nat.mul_le_mul_left _ h
    _ = _ := by simp
#print axioms weightedArcRow
#print axioms weightedNeed
#print axioms arcCapacity
end GraphClassRows
namespace GraphClassRows
variable {n k : ℕ}
theorem diagonalCapacity (A : Fin n → Fin n → Bool) (C : Fin n → Fin k)
    (i : Fin k) (hloop : ∀ x, A x x=false) :
    arcCount A C i i + classCount C i ≤ classCount C i * classCount C i := by
  have hadd : (∑ x : Fin n, ∑ v : Fin n, indicator (C x=i) * indicator (v=x)) =
      classCount C i := by
    unfold classCount
    apply Finset.sum_congr rfl
    intro x _
    rw [← Finset.mul_sum]
    have hs : ∑ v : Fin n, indicator (v=x) = 1 := by simp [indicator]
    rw [hs,mul_one]
  nth_rw 1 [← hadd]
  unfold arcCount
  rw [← Finset.sum_add_distrib]
  unfold classCount
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro x _
  rw [← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro v _
  by_cases hx : C x=i <;> by_cases hv : C v=i <;> by_cases he : v=x
  all_goals (subst_vars; simp_all [indicator])
  all_goals (split; all_goals omega)
def upperEdges (A : Fin n → Fin n → Bool) (C : Fin n → Fin k) (i : Fin k) : ℕ :=
  ∑ x, ∑ v, (indicator (C x=i) * indicator (C v=i) * indicator (A x v=true)) * indicator (x<v)
theorem diagDouble (A : Fin n → Fin n → Bool) (C : Fin n → Fin k)
    (i : Fin k) (hloop : ∀ x, A x x=false) (hsymm : ∀ x v, A x v=A v x) :
    arcCount A C i i=2*upperEdges A C i := by
  have hsplit : ∀ x v : Fin n,
       indicator (C x=i) * indicator (C v=i) * indicator (A x v=true) =
       (indicator (C x=i) * indicator (C v=i) * indicator (A x v=true)) * indicator (x<v) +
       (indicator (C x=i) * indicator (C v=i) * indicator (A x v=true)) * indicator (v<x) := by
    intro x v
    rcases lt_trichotomy x v with h | h | h
    · have hh : ¬v<x := not_lt_of_ge (le_of_lt h)
      simp [indicator,h,hh]
    · subst v
      simp [indicator,hloop]
    · have hh : ¬x<v := not_lt_of_ge (le_of_lt h)
      simp [indicator,h,hh]
  have hs : arcCount A C i i = ∑ x, ∑ v,
      ((indicator (C x=i) * indicator (C v=i) * indicator (A x v=true)) * indicator (x<v) +
      (indicator (C x=i) * indicator (C v=i) * indicator (A x v=true)) * indicator (v<x)) := by
    unfold arcCount
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun v _ => hsplit x v
  rw [hs]
  simp_rw [Finset.sum_add_distrib]
  unfold upperEdges
  rw [two_mul]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro v _
  rw [hsymm v x]
  ac_rfl
#print axioms diagonalCapacity
#print axioms diagDouble
end GraphClassRows

namespace GraphClassRows
variable {n k : ℕ}
theorem weightedClassTotal (C : Fin n → Fin k) (K : Fin k → ℕ) :
    (∑ i, K i * classCount C i) = ∑ x, K (C x) := by
  unfold classCount
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  simp_rw [mul_comm (K _) (indicator (C x=_))]
  exact weightedIndicator C K x
theorem degreeClassBound (A : Fin n → Fin n → Bool) (C : Fin n → Fin k)
    (K : Fin k → ℕ) (hdeg : ∀ x, d A x=K (C x))
    (i : Fin k) (hi : 0<K i) (e : ℕ)
    (htotal : ∑ x, d A x=2*e) :
    classCount C i≤(2*e)/(K i) := by
  apply (Nat.le_div_iff_mul_le hi).2
  rw [mul_comm]
  have hs : K i*classCount C i ≤ ∑ j, K j*classCount C j :=
    Finset.single_le_sum (f:=fun j => K j * classCount C j) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
  rw [weightedClassTotal] at hs
  rw [←htotal]
  simpa only [hdeg] using hs
theorem groupClassBound (C : Fin n → Fin k) (S : Finset (Fin k)) (i : Fin k)
    (hi : i∈S) (z : ℕ) (h : ∑ j∈S, classCount C j=z) :
    classCount C i≤z := by
  rw [←h]
  exact Finset.single_le_sum (fun j _ => Nat.zero_le _) hi
theorem classBoxBound (A : Fin n → Fin n → Bool) (C : Fin n → Fin k)
    (K : Fin k → ℕ) (hdeg : ∀ x, d A x=K (C x))
    (S : Finset (Fin k)) (i : Fin k) (hi : i∈S) (hk : 0<K i)
    (e z : ℕ) (htotal : ∑ x, d A x=2*e) (hgroup : ∑ j∈S, classCount C j=z) :
    classCount C i≤min z (2*e/K i) := by
  exact le_min (groupClassBound C S i hi z hgroup) (degreeClassBound A C K hdeg i hk e htotal)
#print axioms weightedClassTotal
#print axioms classBoxBound
end GraphClassRows

namespace GraphClassRows
variable {n k q : ℕ}
theorem admissibleDegreeTwoRoster (A : Fin n → Fin n → Bool) (C : Fin n → Fin k)
    (K : Fin k → Fin q) (i : Fin k) (S : Fin n → Bool) (need : ℕ)
    (hS : ∀ x, S x=true ↔ C x=i)
    (hDeg : ∀ x, S x=true → d A x=2)
    (hNeed : ∀ x, S x=true → need≤∑ v, indicator (A x v=true)*(K (C v)).val)
    (hPos : ∀ x v, S x=true → A x v=true → 0<(K (C v)).val) :
    ∃ T : Fin q → Fin q → ℕ,
      (∑ a, ∑ b, T a b)=classCount C i ∧
      (∀ a, (∑ u, ∑ v, T u v * (indicator (u=a)+indicator (v=a))) =
        ∑ j, arcCount A C i j * indicator (K j=a)) ∧
      (∀ a b, a.val=0 ∨ b < a ∨ a.val + b.val < need → T a b=0) ∧
      (∀ a b, T a b≤classCount C i) := by
  obtain ⟨L,R,hh⟩ := degreeTwoEndpointMaps A S hDeg
  let T := pairCount S ((K ∘ C) ∘ L) ((K ∘ C) ∘ R)
  have hTotal : (∑ a, ∑ b, T a b)=classCount C i := by
    unfold T
    rw [abstractPairTotal]
    unfold classCount
    simp_rw [show ∀ x, indicator (S x=true)=indicator (C x=i) from fun x => by simp [indicator,hS]]
  refine ⟨T,hTotal,?_,?_,?_⟩
  · intro a
    unfold T
    rw [actualPairMarginal A (K ∘ C) S L R hh, selectedArcByClass A C K i S hS]
  · intro a b hab
    rcases hab with hz|hr|hn
    · apply zeroLabelPair S ((K ∘ C) ∘ L) ((K ∘ C) ∘ R) _ a b hz
      intro x hx
      obtain ⟨_,ha⟩ := hh x hx
      exact ⟨hPos x (L x) hx ((ha (L x)).2 (Or.inl rfl)), hPos x (R x) hx ((ha (R x)).2 (Or.inr rfl))⟩
    · exact reversedPairZero S ((K ∘ C) ∘ L) ((K ∘ C) ∘ R) a b hr
    · exact inadmissiblePairZero A (K ∘ C) S L R need hh hNeed a b hn
  · intro a b
    rw [←hTotal]
    exact le_trans
      (Finset.single_le_sum (f:=fun b=>T a b) (fun _ _ => Nat.zero_le _) (Finset.mem_univ b))
      (Finset.single_le_sum (f:=fun a=>∑ b,T a b) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a))
#print axioms admissibleDegreeTwoRoster
end GraphClassRows

namespace GraphClassRows
variable {n k : ℕ}
def classEdgeCount (A : Fin n → Fin n → Bool) (C : Fin n → Fin k) (i j : Fin k) : ℕ :=
    if i=j then upperEdges A C i else arcCount A C i j
theorem classEdgeSymm (A : Fin n → Fin n → Bool) (C : Fin n → Fin k)
    (hs : ∀ x v, A x v=A v x) (i j : Fin k) :
    classEdgeCount A C i j=classEdgeCount A C j i := by
  by_cases h : i=j
  · subst j
    rfl
  · simp [classEdgeCount,h,Ne.symm h,arcSymm A C hs i j]
theorem classEdgeArc (A : Fin n → Fin n → Bool) (C : Fin n → Fin k)
    (hl : ∀ x, A x x=false) (hs : ∀ x v,A x v=A v x) (i j : Fin k) :
    arcCount A C i j=(if i=j then 2 else 1)*classEdgeCount A C i j := by
  by_cases h : i=j
  · subst j
    simpa [classEdgeCount] using diagDouble A C i hl hs
  · simp [classEdgeCount,h]
theorem generatorDegreeRow (A : Fin n → Fin n → Bool) (C : Fin n → Fin k)
    (K : Fin k → ℕ) (hdeg : ∀ x, d A x=K (C x))
    (hl : ∀ x, A x x=false) (hs : ∀ x v,A x v=A v x) (i : Fin k) :
    (∑ j, (if i=j then 2 else 1)*classEdgeCount A C i j)=K i*classCount C i := by
  simp_rw [←classEdgeArc A C hl hs]
  exact rowDegree A C K hdeg i
theorem generatorWeightedRow (A : Fin n → Fin n → Bool) (C : Fin n → Fin k)
    (K : Fin k → ℕ) (need : ℕ) (i : Fin k)
    (hl : ∀ x, A x x=false) (hs : ∀ x v,A x v=A v x)
    (hn : ∀ x, C x=i → need≤∑ v, indicator (A x v=true)*K (C v)) :
    need*classCount C i ≤ ∑ j, ((if i=j then 2 else 1)*classEdgeCount A C i j)*K j := by
  simp_rw [←classEdgeArc A C hl hs]
  exact weightedNeed A C K i need hn
theorem generatorDiagonalRow (A : Fin n → Fin n → Bool) (C : Fin n → Fin k)
    (hl : ∀ x, A x x=false) (hs : ∀ x v,A x v=A v x)
    (i : Fin k) (U : ℕ) (hU : classCount C i≤U) :
    2*classEdgeCount A C i i+classCount C i≤U*classCount C i := by
  have h := diagonalCapacity A C i hl
  rw [classEdgeArc A C hl hs] at h
  simp at h
  exact le_trans h (Nat.mul_le_mul_right _ hU)
theorem generatorOffDiagonalRow (A : Fin n → Fin n → Bool) (C : Fin n → Fin k)
    (i j : Fin k) (hij : i≠j) (Ui Uj : ℕ)
    (hi : classCount C i≤Ui) (hj : classCount C j≤Uj) :
    classEdgeCount A C i j≤classCount C i*Uj ∧
    classEdgeCount A C i j≤classCount C j*Ui := by
  simp only [classEdgeCount,hij,ite_false]
  have h := arcCapacity A C i j
  exact ⟨le_trans h (Nat.mul_le_mul_left _ hj),le_trans h (by rw [mul_comm]; exact Nat.mul_le_mul_left _ hi)⟩
#print axioms generatorDegreeRow
#print axioms generatorWeightedRow
#print axioms generatorDiagonalRow
#print axioms generatorOffDiagonalRow
end GraphClassRows

namespace GraphClassRows
variable {n : ℕ}
theorem doubleUpperWeighted (M : Fin n → Fin n → ℕ)
    (hs : ∀ x y, M x y=M y x) (hl : ∀ x,M x x=0) :
    (∑ x, ∑ y, M x y)=2*(∑ x, ∑ y,M x y*indicator (x<y)) := by
  have hsplit : ∀ x y : Fin n, M x y =
      M x y*indicator (x<y)+M x y*indicator (y<x) := by
    intro x y
    rcases lt_trichotomy x y with h|h|h
    · simp [indicator,h,not_lt_of_ge (le_of_lt h)]
    · subst y
      simp [hl]
    · simp [indicator,h,not_lt_of_ge (le_of_lt h)]
  calc
    _ = ∑ x, ∑ y, (M x y*indicator (x<y)+M x y*indicator (y<x)) := by
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => hsplit x y
    _ = _ := by
      simp_rw [Finset.sum_add_distrib]
      rw [two_mul]
      congr 1
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      rw [hs y x]
def edgeSet (A : Fin n → Fin n → Bool) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun e => e.1<e.2 ∧ A e.1 e.2=true)
theorem edgeSetFilterCount (A : Fin n → Fin n → Bool) (W : Finset (Fin n)) :
    ((edgeSet A).filter (fun e => e.1∈W ∧ e.2∈W)).card =
      ∑ x, ∑ y, indicator (x∈W)*indicator (y∈W)*indicator (A x y=true)*indicator (x<y) := by
  unfold edgeSet
  rw [Finset.filter_filter]
  have hc : (Finset.univ.filter (fun e : Fin n × Fin n => (e.1<e.2 ∧ A e.1 e.2=true) ∧ e.1∈W ∧ e.2∈W)).card =
      ∑ e∈Finset.univ.filter (fun e : Fin n × Fin n => (e.1<e.2 ∧ A e.1 e.2=true) ∧ e.1∈W ∧ e.2∈W), (1:ℕ) := by simp
  rw [hc,Finset.sum_filter]
  rw [←Finset.univ_product_univ,Finset.sum_product]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  by_cases hx : x∈W <;> by_cases hy : y∈W <;> by_cases ha : A x y=true <;> by_cases hxy : x<y <;>
    simp [indicator,hx,hy,ha,hxy]
#print axioms doubleUpperWeighted
#print axioms edgeSetFilterCount
end GraphClassRows

namespace GraphClassRows
variable {n : ℕ}
theorem degreeSumEdges (A : Fin n → Fin n → Bool)
    (hs : ∀ x y,A x y=A y x) (hl : ∀ x,A x x=false) :
    (∑ x, d A x)=2*(edgeSet A).card := by
  have h := doubleUpperWeighted (fun x y => indicator (A x y=true))
    (fun x y => by rw [hs x y]) (fun x => by simp [indicator,hl])
  unfold d
  rw [h]
  congr 1
  have hc := edgeSetFilterCount A Finset.univ
  simpa [indicator,Finset.mem_univ] using hc.symm
#print axioms degreeSumEdges
end GraphClassRows

namespace GraphClassRows
variable {n k : ℕ}
theorem subsetIndicator (C : Fin n → Fin k) (S : Finset (Fin k)) (v : Fin n) :
    ∑ j∈S, indicator (C v=j)=indicator (C v∈S) := by
  unfold indicator
  simp
theorem subsetArcTally (A : Fin n → Fin n → Bool) (C : Fin n → Fin k)
    (S : Finset (Fin k)) :
    (∑ i∈S, ∑ j∈S, arcCount A C i j)=
      ∑ x, ∑ y, indicator (C x∈S)*indicator (C y∈S)*indicator (A x y=true) := by
  unfold arcCount
  calc
    _ = ∑ i∈S, ∑ x : Fin n, ∑ j∈S, ∑ y : Fin n,
      indicator (C x=i)*indicator (C y=j)*indicator (A x y=true) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ = ∑ x : Fin n, ∑ y : Fin n, ∑ i∈S, ∑ j∈S,
      indicator (C x=i)*indicator (C y=j)*indicator (A x y=true) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      calc
        _ = ∑ i∈S, ∑ y : Fin n, ∑ j∈S,
          indicator (C x=i)*indicator (C y=j)*indicator (A x y=true) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.sum_comm]
        _ = _ := by rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      calc
        _ = ∑ i∈S, indicator (C x=i)*(∑ j∈S, indicator (C y=j))*indicator (A x y=true) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.mul_sum,Finset.sum_mul]
        _ = _ := by
          simp_rw [subsetIndicator]
          rw [←Finset.sum_mul,←Finset.sum_mul,subsetIndicator]
#print axioms subsetArcTally
end GraphClassRows

namespace GraphClassRows
variable {n k : ℕ}
def classUpperTally (A : Fin n → Fin n → Bool) (C : Fin n → Fin k) (S : Finset (Fin k)) : ℕ :=
    ∑ i∈S, ∑ j∈S, classEdgeCount A C i j * indicator (i ≤ j)
theorem classArcDouble (A : Fin n → Fin n → Bool) (C : Fin n → Fin k) (S : Finset (Fin k))
    (hl : ∀ x,A x x=false) (hs : ∀ x y,A x y=A y x) :
    (∑ i∈S, ∑ j∈S, arcCount A C i j)=2*classUpperTally A C S := by
  have hpoint (i j : Fin k) : arcCount A C i j =
      classEdgeCount A C i j*indicator (i ≤ j)+classEdgeCount A C i j*indicator (j ≤ i) := by
    rw [classEdgeArc A C hl hs]
    rcases lt_trichotomy i j with h|h|h
    · simp [indicator,ne_of_lt h,le_of_lt h,not_le_of_gt h]
    · subst j
      simp [indicator,two_mul]
    · simp [indicator,Ne.symm (ne_of_lt h),le_of_lt h,not_le_of_gt h]
  simp_rw [hpoint,Finset.sum_add_distrib]
  unfold classUpperTally
  rw [two_mul]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [classEdgeSymm A C hs j i]
theorem inducedClassTally (A : Fin n → Fin n → Bool) (C : Fin n → Fin k) (S : Finset (Fin k))
    (hl : ∀ x,A x x=false) (hs : ∀ x y,A x y=A y x) :
    classUpperTally A C S =
    ((edgeSet A).filter (fun e => C e.1∈S ∧ C e.2∈S)).card := by
  let W : Finset (Fin n) := Finset.univ.filter (fun x => C x∈S)
  have hmem (x : Fin n) : x∈W ↔ C x∈S := by simp [W]
  have h := doubleUpperWeighted (fun x y => indicator (C x∈S)*indicator (C y∈S)*indicator (A x y=true))
    (fun x y => by rw [hs x y]; ring) (fun x => by simp [indicator,hl])
  have hA := classArcDouble A C S hl hs
  rw [subsetArcTally] at hA
  rw [h] at hA
  have hE := edgeSetFilterCount A W
  simp_rw [hmem] at hE
  omega
#print axioms classArcDouble
#print axioms inducedClassTally
end GraphClassRows

namespace GraphClassRows
variable {n k : ℕ}
theorem classSubsetVertexCount (C : Fin n → Fin k) (S : Finset (Fin k)) :
    (∑ i∈S, classCount C i)=(Finset.univ.filter (fun x => C x∈S)).card := by
  unfold classCount
  rw [Finset.sum_comm]
  simp_rw [subsetIndicator]
  have hc : (Finset.univ.filter (fun x => C x∈S)).card =
      ∑ x∈Finset.univ.filter (fun x => C x∈S), (1:ℕ) := by simp
  rw [hc,Finset.sum_filter]
  rfl
theorem generatorCycleRow (A : Fin n → Fin n → Bool) (C : Fin n → Fin k)
    (S : Finset (Fin k)) (m : ℕ)
    (hl : ∀ x,A x x=false) (hs : ∀ x y,A x y=A y x)
    (hw : (Finset.univ.filter (fun x => C x∈S)).Nonempty)
    (hconn : ∀ a b, Relation.ReflTransGen (fun a b => edgeLabel a b∈edgeSet A) a b)
    (hm : (edgeSet A).card+2=n+m) :
    (classUpperTally A C S : ℤ) - (∑ i∈S, classCount C i : ℕ) ≤ (m : ℤ)-2 := by
  rw [inducedClassTally A C S hl hs,classSubsetVertexCount]
  have h := connectedCycleRow (edgeSet A) (Finset.univ.filter (fun x => C x∈S)) m hw hconn hm
  simpa using h
#print axioms classSubsetVertexCount
#print axioms generatorCycleRow
end GraphClassRows

namespace GraphClassRows
variable {n k : ℕ}
theorem generatorCycleWeak (A : Fin n → Fin n → Bool) (C : Fin n → Fin k)
    (S : Finset (Fin k)) (m : ℕ)
    (hl : ∀ x,A x x=false) (hs : ∀ x y,A x y=A y x)
    (hconn : ∀ a b, Relation.ReflTransGen (fun a b => edgeLabel a b∈edgeSet A) a b)
    (hm : (edgeSet A).card+2=n+m) (hmpos : 1≤m) :
    (classUpperTally A C S : ℤ) - (∑ i∈S, classCount C i : ℕ) ≤ (m : ℤ)-1 := by
  by_cases hw : (Finset.univ.filter (fun x => C x∈S)).Nonempty
  · have h := generatorCycleRow A C S m hl hs hw hconn hm
    omega
  · rw [inducedClassTally A C S hl hs,classSubsetVertexCount]
    have he := Finset.not_nonempty_iff_eq_empty.mp hw
    have hz : ((edgeSet A).filter (fun e => C e.1∈S ∧ C e.2∈S))=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro e h
      have hW : e.1∈Finset.univ.filter (fun x => C x∈S) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp h).2.1⟩
      rw [he] at hW
      exact Finset.notMem_empty _ hW
    rw [he,hz]
    simp
    omega
#print axioms generatorCycleWeak
end GraphClassRows

namespace GraphClassRows
variable {n k : ℕ}
theorem classEdgeBox (A : Fin n → Fin n → Bool) (C : Fin n → Fin k)
    (hl : ∀ x,A x x=false) (hs : ∀ x y,A x y=A y x) (i j : Fin k) :
    classEdgeCount A C i j≤(edgeSet A).card := by
  have hh (a b : Fin k) (hab : a ≤ b) :
      classEdgeCount A C a b≤(edgeSet A).card := by
    let S : Finset (Fin k) := {a,b}
    have ha : a∈S := by simp [S]
    have hb : b∈S := by simp [S]
    have h1 : classEdgeCount A C a b≤∑ j∈S, classEdgeCount A C a j*indicator (a ≤ j) := by
      have h := Finset.single_le_sum (f:=fun j => classEdgeCount A C a j*indicator (a ≤ j)) (fun _ _ => Nat.zero_le _) hb
      simpa [indicator,hab] using h
    have h2 : (∑ j∈S, classEdgeCount A C a j*indicator (a ≤ j)) ≤ classUpperTally A C S :=
      Finset.single_le_sum (f:=fun i => ∑ j∈S, classEdgeCount A C i j*indicator (i ≤ j)) (fun _ _ => Nat.zero_le _) ha
    have h3 : classUpperTally A C S≤(edgeSet A).card := by
      rw [inducedClassTally A C S hl hs]
      exact Finset.card_le_card (Finset.filter_subset _ _)
    exact le_trans h1 (le_trans h2 h3)
  rcases le_total i j with h|h
  · exact hh i j h
  · rw [classEdgeSymm A C hs i j]
    exact hh j i h
theorem nonemptyClassSelection (C : Fin n → Fin k) (D S : Finset (Fin k))
    (hsub : D⊆S) (hpos : 0<∑ i∈D,classCount C i) :
    (Finset.univ.filter (fun x => C x∈S)).Nonempty := by
  have hle : (∑ i∈D,classCount C i)≤∑ i∈S,classCount C i :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
  have hp : 0<∑ i∈S,classCount C i := lt_of_lt_of_le hpos hle
  rw [classSubsetVertexCount] at hp
  exact Finset.card_pos.mp hp
#print axioms classEdgeBox
#print axioms nonemptyClassSelection
end GraphClassRows

namespace GraphClassRows
variable {n k q : ℕ}
def classU (D : Finset (Fin k)) (K : Fin k → Fin q) (dSize lSize e : ℕ) (i : Fin k) : ℕ :=
  min (if i∈D then dSize else lSize) (2*e/(K i).val)
theorem actualGraphFeasible (A : Fin n → Fin n → Bool) (C : Fin n → Fin k)
    (K : Fin k → Fin q) (D : Finset (Fin k)) (i0 : Fin k)
    (dSize lSize m e need : ℕ)
    (hl : ∀ x,A x x=false) (hs : ∀ x y,A x y=A y x)
    (hconn : ∀ a b, Relation.ReflTransGen (fun a b => edgeLabel a b∈edgeSet A) a b)
    (he : (edgeSet A).card=e) (hm : e+2=n+m) (hmpos : 1≤m)
    (hD : ∑ i∈D,classCount C i=dSize) (hL : ∑ i∈Dᶜ,classCount C i=lSize)
    (hdpos : 0<dSize) (hK : ∀ i, 0<(K i).val)
    (hi0 : i0∈D) (h2 : (K i0).val=2)
    (hdeg : ∀ x,d A x=(K (C x)).val)
    (hn : ∀ x,C x∈D → need≤∑ v, indicator (A x v=true)*(K (C v)).val) :
    ∃ T : Fin q → Fin q → ℕ,
      (∑ i, (K i).val*classCount C i)=2*e ∧
      (∀ i, classCount C i≤classU D K dSize lSize e i) ∧
      (∀ i j, classEdgeCount A C i j≤e) ∧
      (∀ i, (∑ j, (if i=j then 2 else 1)*classEdgeCount A C i j)=(K i).val*classCount C i) ∧
      (∀ i∈D,need*classCount C i≤∑ j, ((if i=j then 2 else 1)*classEdgeCount A C i j)*(K j).val) ∧
      (∀ i,2*classEdgeCount A C i i+classCount C i≤classU D K dSize lSize e i*classCount C i) ∧
      (∀ i j,i≠j → classEdgeCount A C i j≤classCount C i*classU D K dSize lSize e j ∧
        classEdgeCount A C i j≤classCount C j*classU D K dSize lSize e i) ∧
      (∑ a, ∑ b,T a b)=classCount C i0 ∧
      (∀ a,(∑ u,∑ v,T u v*(indicator (u=a)+indicator (v=a)))=
        ∑ j, ((if i0=j then 2 else 1)*classEdgeCount A C i0 j)*indicator (K j=a)) ∧
      (∀ a b,a.val=0 ∨ b < a ∨ a.val + b.val < need → T a b=0) ∧
      (∀ a b,T a b≤dSize) ∧
      (∀ S : Finset (Fin k), (classUpperTally A C S:ℤ)-(∑ i∈S,classCount C i:ℕ)≤(m:ℤ)-1) ∧
      (∀ S : Finset (Fin k),D⊆S → (classUpperTally A C S:ℤ)-(∑ i∈S,classCount C i:ℕ)≤(m:ℤ)-2) := by
  classical
  have htot := degreeSumEdges A hs hl
  rw [he] at htot
  have hU (i : Fin k) : classCount C i≤classU D K dSize lSize e i := by
    unfold classU
    by_cases hi : i∈D
    · simp only [hi,ite_true]
      exact classBoxBound A C (fun i => (K i).val) hdeg D i hi (hK i) e dSize htot hD
    · simp only [hi,ite_false]
      exact classBoxBound A C (fun i => (K i).val) hdeg Dᶜ i (by simpa using hi) (hK i) e lSize htot hL
  let S0 (x : Fin n) : Bool := decide (C x=i0)
  have hS : ∀ x,S0 x=true ↔ C x=i0 := by intro x; simp [S0]
  obtain ⟨T,ht,htm,hts,htb⟩ := admissibleDegreeTwoRoster A C K i0 S0 need hS
    (fun x hx => by rw [hdeg,(hS x).1 hx,h2])
    (fun x hx => hn x (by rw [(hS x).1 hx]; exact hi0))
    (fun _ v _ _ => hK (C v))
  refine ⟨T,?_,hU,?_,?_,?_,?_,?_,ht,?_,hts,?_,?_,?_⟩
  · rw [weightedClassTotal (K:=fun i => (K i).val)]
    simpa only [hdeg] using htot
  · intro i j
    simpa [he] using classEdgeBox A C hl hs i j
  · exact generatorDegreeRow A C (fun i => (K i).val) hdeg hl hs
  · intro i hi
    exact generatorWeightedRow A C (fun i => (K i).val) need i hl hs (fun x hx => hn x (by rw [hx]; exact hi))
  · intro i
    exact generatorDiagonalRow A C hl hs i _ (hU i)
  · intro i j hij
    exact generatorOffDiagonalRow A C i j hij _ _ (hU i) (hU j)
  · intro a
    rw [htm]
    simp_rw [←classEdgeArc A C hl hs]
  · intro a b
    exact le_trans (htb a b) (groupClassBound C D i0 hi0 dSize hD)
  · intro S
    exact generatorCycleWeak A C S m hl hs hconn (by rw [he];exact hm) hmpos
  · intro S hsub
    exact generatorCycleRow A C S m hl hs (nonemptyClassSelection C D S hsub (by rw [hD];exact hdpos)) hconn (by rw [he];exact hm)
#print axioms actualGraphFeasible
end GraphClassRows

namespace GraphClassRows
def classIndexCount (dMax lMax : ℕ) : ℕ := (dMax-1)+lMax
def classIndexD (dMax lMax : ℕ) : Finset (Fin (classIndexCount dMax lMax)) :=
  Finset.univ.filter (fun i => i.val<dMax-1)
def classIndexDegree (dMax lMax : ℕ) (i : Fin (classIndexCount dMax lMax)) : Fin (max dMax lMax+1) :=
  ⟨if i.val<dMax-1 then i.val+2 else i.val-(dMax-1)+1, by
    have hi := i.isLt
    unfold classIndexCount at hi
    split <;> omega⟩
def vertexClassIndex (dMax lMax : ℕ) (isD : Bool) (deg : ℕ)
    (h : if isD then 2≤deg ∧ deg≤dMax else 1≤deg ∧ deg≤lMax) :
    Fin (classIndexCount dMax lMax) :=
  ⟨if isD then deg-2 else (dMax-1)+(deg-1), by
    unfold classIndexCount
    cases isD <;> simp_all <;> omega⟩
theorem vertexClassIndexDegree (dMax lMax : ℕ) (isD : Bool) (deg : ℕ)
    (h : if isD then 2≤deg ∧ deg≤dMax else 1≤deg ∧ deg≤lMax) :
    (classIndexDegree dMax lMax (vertexClassIndex dMax lMax isD deg h)).val=deg := by
  cases isD
  · change 1≤deg ∧ deg≤lMax at h
    simp [classIndexDegree,vertexClassIndex]
    omega
  · change 2≤deg ∧ deg≤dMax at h
    simp [classIndexDegree,vertexClassIndex]
    split <;> omega
theorem vertexClassIndexGroup (dMax lMax : ℕ) (isD : Bool) (deg : ℕ)
    (h : if isD then 2≤deg ∧ deg≤dMax else 1≤deg ∧ deg≤lMax) :
    vertexClassIndex dMax lMax isD deg h ∈ classIndexD dMax lMax ↔ isD=true := by
  cases isD
  · change 1≤deg ∧ deg≤lMax at h
    simp [classIndexD,vertexClassIndex]
  · change 2≤deg ∧ deg≤dMax at h
    simp [classIndexD,vertexClassIndex]
    omega
theorem firstClassDegree (dMax lMax : ℕ) (hd : 2≤dMax) :
    ∃ i0 : Fin (classIndexCount dMax lMax),
    i0.val=0 ∧ i0∈classIndexD dMax lMax ∧ (classIndexDegree dMax lMax i0).val=2 := by
  let i0 : Fin (classIndexCount dMax lMax) := ⟨0,by unfold classIndexCount; omega⟩
  refine ⟨i0,rfl,?_,?_⟩
  · simp [classIndexD,i0]
    omega
  · simp [classIndexDegree,i0]
    omega
#print axioms vertexClassIndexDegree
#print axioms vertexClassIndexGroup
#print axioms firstClassDegree
end GraphClassRows

namespace GraphClassRows
variable {n : ℕ}
theorem classIndexDegreePos (dMax lMax : ℕ) (i : Fin (classIndexCount dMax lMax)) :
    0<(classIndexDegree dMax lMax i).val := by
  simp [classIndexDegree]
  split <;> omega
theorem classIndexDegreeDBound (dMax lMax : ℕ) (i : Fin (classIndexCount dMax lMax))
    (hi : i∈classIndexD dMax lMax) :
    (classIndexDegree dMax lMax i).val≤dMax := by
  have hh : i.val<dMax-1 := by simpa [classIndexD] using hi
  simp [classIndexDegree,hh]
  omega
theorem concreteClassBridge (dMax lMax : ℕ) (A : Fin n → Fin n → Bool) (isD : Fin n → Bool)
    (h : ∀ x, if isD x then 2≤d A x ∧ d A x≤dMax else 1≤d A x ∧ d A x≤lMax) :
    ∃ C : Fin n → Fin (classIndexCount dMax lMax),
      (∀ x,d A x=(classIndexDegree dMax lMax (C x)).val) ∧
      (∀ x,C x∈classIndexD dMax lMax ↔ isD x=true) ∧
      (∑ i∈classIndexD dMax lMax,classCount C i)=∑ x, indicator (isD x=true) ∧
      (∑ i∈(classIndexD dMax lMax)ᶜ,classCount C i)=∑ x, indicator (isD x=false) := by
  let C (x : Fin n) := vertexClassIndex dMax lMax (isD x) (d A x) (h x)
  have hd (x : Fin n) : d A x=(classIndexDegree dMax lMax (C x)).val :=
    (vertexClassIndexDegree dMax lMax (isD x) (d A x) (h x)).symm
  have hg (x : Fin n) : C x∈classIndexD dMax lMax ↔ isD x=true :=
    vertexClassIndexGroup dMax lMax (isD x) (d A x) (h x)
  refine ⟨C,hd,hg,?_,?_⟩
  · unfold classCount
    rw [Finset.sum_comm]
    simp_rw [subsetIndicator,hg]
  · unfold classCount
    rw [Finset.sum_comm]
    simp_rw [subsetIndicator]
    apply Finset.sum_congr rfl
    intro x _
    simp [indicator, hg]
#print axioms classIndexDegreePos
#print axioms classIndexDegreeDBound
#print axioms concreteClassBridge
end GraphClassRows

namespace GraphClassRows
variable {n : ℕ}
theorem concreteGraphFeasible (A : Fin n → Fin n → Bool) (isD : Fin n → Bool)
    (dMax lMax dSize lSize m e need : ℕ)
    (hdMax : 2≤dMax)
    (hl : ∀ x,A x x=false) (hs : ∀ x y,A x y=A y x)
    (hconn : ∀ a b, Relation.ReflTransGen (fun a b => edgeLabel a b∈edgeSet A) a b)
    (he : (edgeSet A).card=e) (hm : e+2=n+m) (hmpos : 1≤m)
    (hD : ∑ x,indicator (isD x=true)=dSize)
    (hL : ∑ x,indicator (isD x=false)=lSize)
    (hdpos : 0<dSize)
    (hDeg : ∀ x, if isD x then 2≤d A x ∧ d A x≤dMax else 1≤d A x ∧ d A x≤lMax)
    (hNeed : ∀ x,isD x=true → need≤∑ v,indicator (A x v=true)*d A v) :
    let k := classIndexCount dMax lMax
    let q := max dMax lMax+1
    let K := classIndexDegree dMax lMax
    let D := classIndexD dMax lMax
    ∃ (C : Fin n → Fin k) (i0 : Fin k), i0.val=0 ∧
    (∑ i∈D,classCount C i)=dSize ∧ (∑ i∈Dᶜ,classCount C i)=lSize ∧
    ∃ T : Fin q → Fin q → ℕ,
      (∑ i, (K i).val*classCount C i)=2*e ∧
      (∀ i, classCount C i≤classU D K dSize lSize e i) ∧
      (∀ i j, classEdgeCount A C i j≤e) ∧
      (∀ i, (∑ j, (if i=j then 2 else 1)*classEdgeCount A C i j)=(K i).val*classCount C i) ∧
      (∀ i∈D,need*classCount C i≤∑ j, ((if i=j then 2 else 1)*classEdgeCount A C i j)*(K j).val) ∧
      (∀ i,2*classEdgeCount A C i i+classCount C i≤classU D K dSize lSize e i*classCount C i) ∧
      (∀ i j,i≠j → classEdgeCount A C i j≤classCount C i*classU D K dSize lSize e j ∧
        classEdgeCount A C i j≤classCount C j*classU D K dSize lSize e i) ∧
      (∑ a, ∑ b,T a b)=classCount C i0 ∧
      (∀ a,(∑ u,∑ v,T u v*(indicator (u=a)+indicator (v=a)))=
        ∑ j, ((if i0=j then 2 else 1)*classEdgeCount A C i0 j)*indicator (K j=a)) ∧
      (∀ a b,a.val=0 ∨ b < a ∨ a.val + b.val < need → T a b=0) ∧
      (∀ a b,T a b≤dSize) ∧
      (∀ S : Finset (Fin k), (classUpperTally A C S:ℤ)-(∑ i∈S,classCount C i:ℕ)≤(m:ℤ)-1) ∧
      (∀ S : Finset (Fin k),D⊆S → (classUpperTally A C S:ℤ)-(∑ i∈S,classCount C i:ℕ)≤(m:ℤ)-2) := by
  dsimp only
  obtain ⟨C,hd,hg,hD',hL'⟩ := concreteClassBridge dMax lMax A isD hDeg
  obtain ⟨i0,h0,hi0,h2⟩ := firstClassDegree dMax lMax hdMax
  refine ⟨C,i0,h0,hD'.trans hD,hL'.trans hL,?_⟩
  apply actualGraphFeasible A C (classIndexDegree dMax lMax) (classIndexD dMax lMax) i0 dSize lSize m e need hl hs hconn he hm hmpos
    (hD'.trans hD) (hL'.trans hL) hdpos (classIndexDegreePos dMax lMax) hi0 h2 hd
  intro x hx
  have hh := hNeed x ((hg x).1 hx)
  simpa only [hd] using hh
#print axioms concreteGraphFeasible
end GraphClassRows

namespace GraphClassRows
inductive GVar (k q : ℕ)
  | N (i : Fin k)
  | E (i j : Fin k)
  | T (a b : Fin q)
  deriving DecidableEq, Repr
def columnRoster (k q need : ℕ) : List (GVar k q) :=
    (List.finRange k).map GVar.N ++
    (List.finRange k).flatMap (fun i => ((List.finRange k).filter (fun j => decide (i ≤ j))).map (GVar.E i)) ++
    (List.finRange q).flatMap (fun a => ((List.finRange q).filter
        (fun b => decide (0 < a.val ∧ a ≤ b ∧ need ≤ a.val + b.val))).map (GVar.T a))
theorem rosterMemN {k q need : ℕ} (i : Fin k) :
    GVar.N i∈columnRoster k q need := by
  simp [columnRoster]
theorem rosterMemE {k q need : ℕ} (i j : Fin k) (hij : i ≤ j) :
    GVar.E i j∈columnRoster k q need := by
  simp [columnRoster,hij]
theorem rosterMemT {k q need : ℕ} (a b : Fin q) (ha : 0 < a.val) (hab : a ≤ b) (hn : need ≤ a.val + b.val) :
    GVar.T a b∈columnRoster k q need := by
  simp [columnRoster,ha,hab,hn]
theorem rosterTOnly {k q need : ℕ} (a b : Fin q) :
    GVar.T a b∈columnRoster k q need ↔ 0 < a.val ∧ a ≤ b ∧ need ≤ a.val + b.val := by
  simp [columnRoster]
theorem rosterEOnly {k q need : ℕ} (i j : Fin k) :
    GVar.E i j∈columnRoster k q need ↔ i ≤ j := by
  simp [columnRoster]
def gVal {n k q : ℕ} (A : Fin n → Fin n → Bool) (C : Fin n → Fin k)
    (T : Fin q → Fin q → ℕ) : GVar k q → ℕ
  | .N i => classCount C i
  | .E i j => classEdgeCount A C i j
  | .T a b => T a b
def gBox {k q : ℕ} (U : Fin k → ℕ) (e dSize : ℕ) : GVar k q → ℕ
  | .N i => U i
  | .E _ _ => e
  | .T _ _ => dSize
theorem gValBox {n k q : ℕ} (A : Fin n → Fin n → Bool) (C : Fin n → Fin k)
    (T : Fin q → Fin q → ℕ) (U : Fin k → ℕ) (e dSize : ℕ)
    (hN : ∀ i,classCount C i≤U i) (hE : ∀ i j,classEdgeCount A C i j≤e)
    (hT : ∀ a b,T a b≤dSize) (v : GVar k q) :
    gVal A C T v≤gBox U e dSize v := by
  cases v with
  | N i => exact hN i
  | E i j => exact hE i j
  | T a b => exact hT a b
#print axioms rosterMemN
#print axioms rosterMemE
#print axioms rosterMemT
#print axioms rosterTOnly
#print axioms rosterEOnly
#print axioms gValBox
end GraphClassRows

namespace GraphClassRows
variable {k q : ℕ}
def indexCol (need : ℕ) (v : GVar k q) : ℕ :=
  (columnRoster k q need).idxOf v
def numericValues (need : ℕ) (f : GVar k q → ℤ) (j : ℕ) : ℤ :=
  ((columnRoster k q need)[j]?).map f |>.getD 0
theorem numericValuesIndex (need : ℕ) (f : GVar k q → ℤ) (v : GVar k q)
    (h : v∈columnRoster k q need) :
    numericValues need f (indexCol need v)=f v := by
  unfold numericValues indexCol
  rw [List.getElem?_idxOf h]
  rfl
theorem indexColBound (need : ℕ) (v : GVar k q) (h : v∈columnRoster k q need) :
    indexCol need v < (columnRoster k q need).length :=
  List.idxOf_lt_length_iff.mpr h
theorem numericValuesZeroOutside (need : ℕ) (f : GVar k q → ℤ) (i : ℕ)
    (h : (columnRoster k q need).length ≤ i) :
    numericValues need f i=0 := by
  unfold numericValues
  simp [List.getElem?_eq_none h]
#print axioms numericValuesIndex
#print axioms indexColBound
end GraphClassRows

namespace GraphClassRows
variable {k q : ℕ}
def termEval (f : GVar k q → ℤ) (terms : List (GVar k q × ℤ)) : ℤ :=
  (terms.map (fun t => t.2 * f t.1)).sum
def encodeTerms (need : ℕ) (terms : List (GVar k q × ℤ)) : List (ℕ × ℤ) :=
  terms.map (fun t => (indexCol need t.1,t.2))
def sparseEval (f : ℕ → ℤ) (terms : List (ℕ × ℤ)) : ℤ :=
  (terms.map (fun t => t.2*f t.1)).sum
theorem encodeTermsSound (need : ℕ) (f : GVar k q → ℤ) (r : List (GVar k q × ℤ))
    (h : ∀ t∈r, t.1∈columnRoster k q need) :
    sparseEval (numericValues need f) (encodeTerms need r)=termEval f r := by
  induction r with
  | nil => rfl
  | cons t r ih =>
    have ht := h t (by simp)
    have hr : ∀ u∈r,u.1∈columnRoster k q need := fun u hu=>h u (by simp [hu])
    simp [sparseEval,encodeTerms,termEval] at ih ⊢
    have hn := numericValuesIndex need f t.1 ht
    rw [hn,ih (fun a b hab => hr (a,b) hab)]
def edgeVar (q : ℕ) (i j : Fin k) : GVar k q := .E (min i j) (max i j)
theorem edgeVarMem (q need : ℕ) (i j : Fin k) :
    edgeVar q i j ∈ columnRoster k q need :=
  rosterMemE _ _ (le_trans (min_le_left _ _) (le_max_left _ _))
theorem edgeVarValue {n : ℕ} (A : Fin n → Fin n → Bool) (C : Fin n → Fin k)
    (T : Fin q → Fin q → ℕ) (hs : ∀ x y,A x y=A y x) (i j : Fin k) :
    gVal A C T (edgeVar q i j)=classEdgeCount A C i j := by
  rcases le_total i j with h|h
  · simp [edgeVar,gVal,min_eq_left h,max_eq_right h]
  · simpa [edgeVar,gVal,min_eq_right h,max_eq_left h] using classEdgeSymm A C hs j i
def degreeTerms (q : ℕ) (K : Fin k → ℕ) (i : Fin k) : List (GVar k q × ℤ) :=
  (.N i,-(K i:ℤ)) :: (List.finRange k).map (fun j=>(edgeVar q i j,if i=j then 2 else 1))
def weightedTerms (q : ℕ) (K : Fin k → ℕ) (need : ℕ) (i : Fin k) : List (GVar k q × ℤ) :=
  (.N i,(need:ℤ)) :: (List.finRange k).map (fun j=>(edgeVar q i j,-((if i=j then 2 else 1)*(K j:ℤ))))
theorem degreeTermsMem (q need : ℕ) (K : Fin k → ℕ) (i : Fin k) (t : GVar k q × ℤ)
    (ht : t∈degreeTerms q K i) : t.1∈columnRoster k q need := by
  simp only [degreeTerms,List.mem_cons,List.mem_map] at ht
  rcases ht with rfl|⟨j,_,rfl⟩
  · exact rosterMemN _
  · exact edgeVarMem q need i j
theorem weightedTermsMem (q need : ℕ) (K : Fin k → ℕ) (i : Fin k) (t : GVar k q × ℤ)
    (ht : t∈weightedTerms q K need i) : t.1∈columnRoster k q need := by
  simp only [weightedTerms,List.mem_cons,List.mem_map] at ht
  rcases ht with rfl|⟨j,_,rfl⟩
  · exact rosterMemN _
  · exact edgeVarMem q need i j
#print axioms encodeTermsSound
#print axioms degreeTermsMem
#print axioms weightedTermsMem
end GraphClassRows

namespace GraphClassRows
variable {n k q : ℕ}
theorem finRangeSumInt (f : Fin k → ℤ) :
    ((List.finRange k).map f).sum=∑ i,f i := by
  rw [←List.sum_toFinset f (List.nodup_finRange k),List.toFinset_finRange]
theorem degreeTermsEval (A : Fin n → Fin n → Bool) (C : Fin n → Fin k)
    (T : Fin q → Fin q → ℕ) (K : Fin k → ℕ) (i : Fin k)
    (hs : ∀ x y,A x y=A y x)
    (h : (∑ j,(if i=j then 2 else 1)*classEdgeCount A C i j)=K i*classCount C i) :
    termEval (fun v => (gVal A C T v:ℤ)) (degreeTerms q K i)=0 := by
  unfold termEval degreeTerms
  simp only [List.map_cons,List.sum_cons,List.map_map,gVal]
  rw [finRangeSumInt]
  change -(K i:ℤ)*(classCount C i:ℤ)+∑ j:Fin k,(if i=j then 2 else 1)*(gVal A C T (edgeVar q i j):ℤ)=0
  simp_rw [edgeVarValue A C T hs]
  have hh : (∑ j:Fin k,(if i=j then 2 else 1)*(classEdgeCount A C i j:ℤ)) =
      (K i:ℤ)*classCount C i := by
    exact_mod_cast h
  rw [hh]
  ring
theorem weightedTermsEval (A : Fin n → Fin n → Bool) (C : Fin n → Fin k)
    (T : Fin q → Fin q → ℕ) (K : Fin k → ℕ) (need : ℕ) (i : Fin k)
    (hs : ∀ x y,A x y=A y x)
    (h : need*classCount C i≤∑ j,((if i=j then 2 else 1)*classEdgeCount A C i j)*K j) :
    termEval (fun v => (gVal A C T v:ℤ)) (weightedTerms q K need i)≤0 := by
  unfold termEval weightedTerms
  simp only [List.map_cons,List.sum_cons,List.map_map,gVal]
  rw [finRangeSumInt]
  change (need:ℤ)*(classCount C i:ℤ)+∑ j:Fin k,-((if i=j then 2 else 1)*(K j:ℤ))*(gVal A C T (edgeVar q i j):ℤ)≤0
  simp_rw [edgeVarValue A C T hs,neg_mul]
  rw [Finset.sum_neg_distrib]
  have hh : (need:ℤ)*classCount C i≤
      ∑ j:Fin k,((if i=j then 2 else 1)*(K j:ℤ))*(classEdgeCount A C i j:ℤ) := by
    have hc : (need:ℤ)*classCount C i≤
      ∑ j:Fin k,((if i=j then 2 else 1)*(classEdgeCount A C i j:ℤ))*(K j:ℤ) := by
      exact_mod_cast h
    convert hc using 1
    apply Finset.sum_congr rfl
    intro j _
    ring
  omega
#print axioms degreeTermsEval
#print axioms weightedTermsEval
end GraphClassRows

namespace GraphClassRows
variable {n k q : ℕ}
def diagTerms (q : ℕ) (U : Fin k → ℕ) (i : Fin k) : List (GVar k q × ℤ) :=
  [(.E i i,2),(.N i,1-(U i:ℤ))]
def offTerms (q : ℕ) (U : Fin k → ℕ) (i j : Fin k) : List (GVar k q × ℤ) :=
  [(edgeVar q i j,1),(.N i,-(U j:ℤ))]
def groupTerms (q : ℕ) (S : Finset (Fin k)) : List (GVar k q × ℤ) :=
  ((List.finRange k).filter (fun i=>decide (i∈S))).map (fun i=>(.N i,1))
def totalTerms (q : ℕ) (K : Fin k → ℕ) : List (GVar k q × ℤ) :=
  (List.finRange k).map (fun i=>(.N i,(K i:ℤ)))
theorem diagTermsEval (A : Fin n → Fin n → Bool) (C : Fin n → Fin k) (T : Fin q → Fin q → ℕ)
    (U : Fin k → ℕ) (i : Fin k)
    (h : 2*classEdgeCount A C i i+classCount C i≤U i*classCount C i) :
    termEval (fun v => (gVal A C T v:ℤ)) (diagTerms q U i)≤0 := by
  have hh : (2:ℤ)*classEdgeCount A C i i+classCount C i≤(U i:ℤ)*classCount C i := by exact_mod_cast h
  simp [termEval,diagTerms,gVal,sub_mul]
  omega
theorem offTermsEval (A : Fin n → Fin n → Bool) (C : Fin n → Fin k) (T : Fin q → Fin q → ℕ)
    (U : Fin k → ℕ) (i j : Fin k) (hs : ∀ x y,A x y=A y x)
    (h : classEdgeCount A C i j≤classCount C i*U j) :
    termEval (fun v => (gVal A C T v:ℤ)) (offTerms q U i j)≤0 := by
  have hh : (classEdgeCount A C i j:ℤ)≤(classCount C i:ℤ)*U j := by exact_mod_cast h
  simp only [termEval,offTerms,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  rw [edgeVarValue A C T hs]
  simp [gVal]
  rw [mul_comm (U j:ℤ)]
  omega
theorem groupTermsEval (A : Fin n → Fin n → Bool) (C : Fin n → Fin k) (T : Fin q → Fin q → ℕ)
    (S : Finset (Fin k)) (z : ℕ) (h : ∑ i∈S,classCount C i=z) :
    termEval (fun v => (gVal A C T v:ℤ)) (groupTerms q S)=(z:ℤ) := by
  unfold termEval groupTerms
  simp only [List.map_map]
  change (((List.finRange k).filter (fun i=>decide (i∈S))).map (fun i => (1:ℤ)*(classCount C i:ℤ))).sum=(z:ℤ)
  rw [←List.sum_toFinset _ ((List.nodup_finRange k).filter _)]
  have hf : ((List.finRange k).filter (fun i=>decide (i∈S))).toFinset=S := by
    ext i
    simp
  rw [hf]
  simp only [one_mul]
  exact_mod_cast h
theorem totalTermsEval (A : Fin n → Fin n → Bool) (C : Fin n → Fin k) (T : Fin q → Fin q → ℕ)
    (K : Fin k → ℕ) (e : ℕ) (h : ∑ i,K i*classCount C i=2*e) :
    termEval (fun v => (gVal A C T v:ℤ)) (totalTerms q K)=2*(e:ℤ) := by
  unfold termEval totalTerms
  simp only [List.map_map]
  change (((List.finRange k).map (fun i => (K i:ℤ)*(classCount C i:ℤ))).sum)=2*(e:ℤ)
  rw [finRangeSumInt]
  exact_mod_cast h
#print axioms diagTermsEval
#print axioms offTermsEval
#print axioms groupTermsEval
#print axioms totalTermsEval
end GraphClassRows

namespace GraphClassRows
variable {k q : ℕ}
def pairTerms (k q need : ℕ) (w : Fin q → Fin q → ℤ) : List (GVar k q × ℤ) :=
  (List.finRange q).flatMap (fun a => ((List.finRange q).filter
    (fun b => decide (0 < a.val ∧ a ≤ b ∧ need ≤ a.val + b.val))).map (fun b => (.T a b,w a b)))
theorem pairTermsMem (k q need : ℕ) (w : Fin q → Fin q → ℤ)
    (t : GVar k q × ℤ) (ht : t∈pairTerms k q need w) :
    t.1∈columnRoster k q need := by
  simp only [pairTerms,List.mem_flatMap,List.mem_map,List.mem_filter,List.mem_finRange,true_and,decide_eq_true_eq] at ht
  obtain ⟨a,b,hb,rfl⟩ := ht
  exact rosterMemT a b hb.1 hb.2.1 hb.2.2
theorem pairTermsEval {n : ℕ} (A : Fin n → Fin n → Bool) (C : Fin n → Fin k) (T : Fin q → Fin q → ℕ)
    (need : ℕ) (w : Fin q → Fin q → ℤ)
    (hz : ∀ a b,a.val=0 ∨ b < a ∨ a.val + b.val < need → T a b=0) :
    termEval (fun v => (gVal A C T v:ℤ)) (pairTerms k q need w)=
      ∑ a,∑ b,w a b*(T a b:ℤ) := by
  unfold termEval pairTerms
  rw [List.map_flatMap]
  simp only [List.map_map]
  change ((List.finRange q).flatMap (fun a =>
    ((List.finRange q).filter (fun b => decide (0 < a.val ∧ a ≤ b ∧ need ≤ a.val + b.val))).map
      (fun b=>w a b*(T a b:ℤ)))).sum = ∑ a,∑ b,w a b*(T a b:ℤ)
  rw [List.flatMap_def,List.sum_flatten,List.map_map]
  change ((List.finRange q).map (fun a : Fin q =>
    (((List.finRange q).filter (fun b => decide (0 < a.val ∧ a ≤ b ∧ need ≤ a.val + b.val))).map
      (fun b => w a b*(T a b:ℤ))).sum)).sum = ∑ a,∑ b,w a b*(T a b:ℤ)
  rw [finRangeSumInt]
  apply Finset.sum_congr rfl
  intro a _
  rw [←List.sum_toFinset _ ((List.nodup_finRange q).filter (fun b => decide (0 < a.val ∧ a ≤ b ∧ need ≤ a.val + b.val))),List.toFinset_filter,List.toFinset_finRange]
  simp only [decide_eq_true_eq,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro b _
  by_cases h : 0 < a.val ∧ a ≤ b ∧ need ≤ a.val + b.val
  · simp [h]
  · have he : a.val=0 ∨ b < a ∨ a.val + b.val < need := by
      push Not at h
      omega
    simp [h,hz a b he]
#print axioms pairTermsMem
#print axioms pairTermsEval
end GraphClassRows

namespace GraphClassRows
variable {n k q : ℕ}
theorem diagTermsMem (q need : ℕ) (U : Fin k → ℕ) (i : Fin k)
    (t : GVar k q × ℤ) (ht : t∈diagTerms q U i) : t.1∈columnRoster k q need := by
  simp only [diagTerms,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact rosterMemE _ _ le_rfl
  · exact rosterMemN _
theorem offTermsMem (q need : ℕ) (U : Fin k → ℕ) (i j : Fin k)
    (t : GVar k q × ℤ) (ht : t∈offTerms q U i j) : t.1∈columnRoster k q need := by
  simp only [offTerms,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact edgeVarMem q need _ _
  · exact rosterMemN _
theorem groupTermsMem (q need : ℕ) (S : Finset (Fin k))
    (t : GVar k q × ℤ) (ht : t∈groupTerms q S) : t.1∈columnRoster k q need := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp ht
  exact rosterMemN _
theorem totalTermsMem (q need : ℕ) (K : Fin k → ℕ)
    (t : GVar k q × ℤ) (ht : t∈totalTerms q K) : t.1∈columnRoster k q need := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp ht
  exact rosterMemN _
theorem termEvalAppend (f : GVar k q → ℤ) (r s : List (GVar k q × ℤ)) :
    termEval f (r++s)=termEval f r+termEval f s := by
  simp [termEval,List.sum_append]
theorem termEvalCons (f : GVar k q → ℤ) (t : GVar k q × ℤ) (r : List (GVar k q × ℤ)) :
    termEval f (t::r)=t.2*f t.1+termEval f r := by
  rfl
def pairTotalTerms (q need : ℕ) (i0 : Fin k) : List (GVar k q × ℤ) :=
  (.N i0,-1)::pairTerms k q need (fun _ _ => 1)
theorem pairTotalTermsMem (q need : ℕ) (i0 : Fin k) (t : GVar k q × ℤ)
    (ht : t∈pairTotalTerms q need i0) : t.1∈columnRoster k q need := by
  rcases List.mem_cons.mp ht with rfl|h
  · exact rosterMemN _
  · exact pairTermsMem k q need _ _ h
theorem pairTotalTermsEval (A : Fin n → Fin n → Bool) (C : Fin n → Fin k)
    (T : Fin q → Fin q → ℕ) (need : ℕ) (i0 : Fin k)
    (hz : ∀ a b,a.val=0 ∨ b < a ∨ a.val + b.val < need → T a b=0)
    (h : (∑ a,∑ b,T a b)=classCount C i0) :
    termEval (fun v => (gVal A C T v:ℤ)) (pairTotalTerms q need i0)=0 := by
  unfold pairTotalTerms
  rw [termEvalCons,pairTermsEval A C T need _ hz]
  simp only [gVal,one_mul,neg_mul]
  have hh : (∑ a,∑ b,(T a b:ℤ))=classCount C i0 := by exact_mod_cast h
  rw [hh]
  ring
#print axioms diagTermsMem
#print axioms offTermsMem
#print axioms groupTermsMem
#print axioms totalTermsMem
#print axioms termEvalAppend
#print axioms termEvalCons
#print axioms pairTotalTermsMem
#print axioms pairTotalTermsEval
end GraphClassRows

namespace GraphClassRows
variable {n k q : ℕ}
def pairMarginalTerms (q need : ℕ) (K : Fin k → Fin q) (i0 : Fin k) (a : Fin q) :
    List (GVar k q × ℤ) :=
  pairTerms k q need (fun u v => (indicator (u=a):ℤ)+(indicator (v=a):ℤ)) ++
  (List.finRange k).map (fun j => (edgeVar q i0 j,-((if i0=j then 2 else 1)*(indicator (K j=a):ℤ))))
theorem pairMarginalTermsMem (q need : ℕ) (K : Fin k → Fin q) (i0 : Fin k) (a : Fin q)
    (t : GVar k q × ℤ) (ht : t∈pairMarginalTerms q need K i0 a) : t.1∈columnRoster k q need := by
  rcases List.mem_append.mp ht with h|h
  · exact pairTermsMem k q need _ _ h
  · obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
    exact edgeVarMem q need _ _
theorem pairMarginalTermsEval (A : Fin n → Fin n → Bool) (C : Fin n → Fin k)
    (T : Fin q → Fin q → ℕ) (need : ℕ) (K : Fin k → Fin q) (i0 : Fin k) (a : Fin q)
    (hs : ∀ x y,A x y=A y x)
    (hz : ∀ u v,u.val=0 ∨ v < u ∨ u.val + v.val < need → T u v=0)
    (h : (∑ u,∑ v,T u v*(indicator (u=a)+indicator (v=a)))=
        ∑ j, ((if i0=j then 2 else 1)*classEdgeCount A C i0 j)*indicator (K j=a)) :
    termEval (fun v => (gVal A C T v:ℤ)) (pairMarginalTerms q need K i0 a)=0 := by
  unfold pairMarginalTerms
  rw [termEvalAppend,pairTermsEval A C T need _ hz]
  unfold termEval
  simp only [List.map_map]
  change (∑ u,∑ v,((indicator (u=a):ℤ)+(indicator (v=a):ℤ))*(T u v:ℤ))+
      ((List.finRange k).map (fun j => -((if i0=j then 2 else 1)*(indicator (K j=a):ℤ))*(gVal A C T (edgeVar q i0 j):ℤ))).sum=0
  rw [finRangeSumInt]
  simp_rw [edgeVarValue A C T hs,neg_mul]
  rw [Finset.sum_neg_distrib]
  have hh : (∑ u,∑ v,(T u v:ℤ)*((indicator (u=a):ℤ)+(indicator (v=a):ℤ)))=
        ∑ j, ((if i0=j then 2 else 1)*(classEdgeCount A C i0 j:ℤ))*(indicator (K j=a):ℤ) := by exact_mod_cast h
  have hleft : (∑ u,∑ v,((indicator (u=a):ℤ)+(indicator (v=a):ℤ))*(T u v:ℤ))=
      ∑ u,∑ v,(T u v:ℤ)*((indicator (u=a):ℤ)+(indicator (v=a):ℤ)) := by
    apply Finset.sum_congr rfl
    intro u _
    apply Finset.sum_congr rfl
    intro v _
    ring
  have hright : (∑ j,((if i0=j then 2 else 1)*(indicator (K j=a):ℤ))*(classEdgeCount A C i0 j:ℤ))=
        ∑ j, ((if i0=j then 2 else 1)*(classEdgeCount A C i0 j:ℤ))*(indicator (K j=a):ℤ) := by
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hleft,hh,hright]
  ring
#print axioms pairMarginalTermsMem
#print axioms pairMarginalTermsEval
end GraphClassRows

namespace GraphClassRows
variable {n k q : ℕ}
def cycleEdgeTerms (q : ℕ) (S : Finset (Fin k)) : List (GVar k q × ℤ) :=
  ((List.finRange k).filter (fun i=>decide (i∈S))).flatMap (fun i =>
    ((List.finRange k).filter (fun j=>decide (j∈S ∧ i≤j))).map (fun j=>(.E i j,1)))
def cycleVertexTerms (q : ℕ) (S : Finset (Fin k)) : List (GVar k q × ℤ) :=
  ((List.finRange k).filter (fun i=>decide (i∈S))).map (fun i=>(.N i,-1))
def cycleTerms (q : ℕ) (S : Finset (Fin k)) : List (GVar k q × ℤ) :=
  cycleEdgeTerms q S ++ cycleVertexTerms q S
theorem cycleTermsMem (q need : ℕ) (S : Finset (Fin k))
    (t : GVar k q × ℤ) (ht : t∈cycleTerms q S) : t.1∈columnRoster k q need := by
  rcases List.mem_append.mp ht with h|h
  · simp only [cycleEdgeTerms,List.mem_flatMap,List.mem_map,List.mem_filter,List.mem_finRange,true_and,decide_eq_true_eq] at h
    obtain ⟨i,_,j,hj,rfl⟩ := h
    exact rosterMemE i j hj.2
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    exact rosterMemN _
theorem cycleEdgeTermsEval (A : Fin n → Fin n → Bool) (C : Fin n → Fin k)
    (T : Fin q → Fin q → ℕ) (S : Finset (Fin k)) :
    termEval (fun v => (gVal A C T v:ℤ)) (cycleEdgeTerms q S)=(classUpperTally A C S:ℤ) := by
  unfold termEval cycleEdgeTerms
  rw [List.map_flatMap]
  simp only [List.map_map]
  change (((List.finRange k).filter (fun i=>decide (i∈S))).flatMap (fun i =>
    ((List.finRange k).filter (fun j=>decide (j∈S ∧ i≤j))).map (fun j=>1*(classEdgeCount A C i j:ℤ)))).sum = _
  rw [List.flatMap_def,List.sum_flatten,List.map_map]
  change (((List.finRange k).filter (fun i=>decide (i∈S))).map (fun i =>
    (((List.finRange k).filter (fun j=>decide (j∈S ∧ i≤j))).map (fun j=>1*(classEdgeCount A C i j:ℤ))).sum)).sum = _
  rw [←List.sum_toFinset _ ((List.nodup_finRange k).filter _)]
  have hf : ((List.finRange k).filter (fun i=>decide (i∈S))).toFinset=S := by
    ext i
    simp
  rw [hf]
  unfold classUpperTally
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  rw [←List.sum_toFinset _ ((List.nodup_finRange k).filter _),List.toFinset_filter,List.toFinset_finRange]
  have hg : (Finset.univ.filter (fun j : Fin k => decide (j∈S ∧ i≤j))) =
      S.filter (fun j=>i≤j) := by
    ext j
    simp
  rw [hg,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : i≤j <;> simp [h,indicator]
theorem cycleVertexTermsEval (A : Fin n → Fin n → Bool) (C : Fin n → Fin k)
    (T : Fin q → Fin q → ℕ) (S : Finset (Fin k)) :
    termEval (fun v => (gVal A C T v:ℤ)) (cycleVertexTerms q S)=-(∑ i∈S,classCount C i:ℕ) := by
  unfold termEval cycleVertexTerms
  simp only [List.map_map]
  change (((List.finRange k).filter (fun i=>decide (i∈S))).map (fun i => (-1:ℤ)*(classCount C i:ℤ))).sum=_
  rw [←List.sum_toFinset _ ((List.nodup_finRange k).filter _)]
  have hf : ((List.finRange k).filter (fun i=>decide (i∈S))).toFinset=S := by
    ext i
    simp
  rw [hf]
  simp only [neg_mul,one_mul,Finset.sum_neg_distrib,Nat.cast_sum]
theorem cycleTermsEval (A : Fin n → Fin n → Bool) (C : Fin n → Fin k)
    (T : Fin q → Fin q → ℕ) (S : Finset (Fin k)) :
    termEval (fun v => (gVal A C T v:ℤ)) (cycleTerms q S)=
      (classUpperTally A C S:ℤ)-(∑ i∈S,classCount C i:ℕ) := by
  unfold cycleTerms
  rw [termEvalAppend,cycleEdgeTermsEval,cycleVertexTermsEval]
  ring
#print axioms cycleTermsMem
#print axioms cycleEdgeTermsEval
#print axioms cycleVertexTermsEval
#print axioms cycleTermsEval
end GraphClassRows

namespace GraphClassRows
variable {k q : ℕ}
def negateTerms (r : List (GVar k q × ℤ)) : List (GVar k q × ℤ) :=
  r.map (fun t=>(t.1,-t.2))
theorem negateTermsMem (need : ℕ) (r : List (GVar k q × ℤ))
    (h : ∀ t∈r,t.1∈columnRoster k q need) :
    ∀ t∈negateTerms r,t.1∈columnRoster k q need := by
  intro t ht
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
  exact h u hu
theorem negateTermsEval (f : GVar k q → ℤ) (r : List (GVar k q × ℤ)) :
    termEval f (negateTerms r) = -termEval f r := by
  induction r with
  | nil => simp [termEval,negateTerms]
  | cons t r ih =>
    simp only [negateTerms,List.map_cons,termEval,List.sum_cons,neg_mul] at ih ⊢
    rw [ih]
    ring
def normalizeTerms (r : List (ℕ × ℤ)) : List (ℕ × ℤ) :=
  (r.filter (fun t=>decide (t.2≠0))).mergeSort (fun x y=>x.1≤y.1)
theorem filterZeroEval (f : ℕ→ℤ) (r : List (ℕ × ℤ)) :
    sparseEval f (r.filter (fun t=>decide (t.2≠0)))=sparseEval f r := by
  induction r with
  | nil => rfl
  | cons t r ih =>
    by_cases h : t.2=0
    · simp [sparseEval,h] at ih ⊢
      exact ih
    · simp [sparseEval,h] at ih ⊢
      exact ih
theorem normalizeTermsEval (f : ℕ→ℤ) (r : List (ℕ × ℤ)) :
    sparseEval f (normalizeTerms r)=sparseEval f r := by
  unfold normalizeTerms
  calc
    sparseEval f ((r.filter (fun t=>decide (t.2≠0))).mergeSort (fun x y=>x.1≤y.1)) =
        sparseEval f (r.filter (fun t=>decide (t.2≠0))) := by
      unfold sparseEval
      exact List.Perm.sum_eq (List.Perm.map (fun t : ℕ×ℤ => t.2*f t.1) (List.mergeSort_perm _ _))
    _ = sparseEval f r := filterZeroEval f r
#print axioms negateTermsMem
#print axioms negateTermsEval
#print axioms filterZeroEval
#print axioms normalizeTermsEval
end GraphClassRows

namespace GraphClassRows
variable {k q : ℕ}
abbrev TypedRow (k q : ℕ) := List (GVar k q × ℤ) × ℤ
abbrev NumericRow := List (ℕ × ℤ) × ℤ
def cycleSet (K : Fin k→Fin q) (D : Finset (Fin k)) (lo h : ℕ) : Finset (Fin k) :=
  Finset.univ.filter (fun i => h≤(K i).val ∨ (i∈D ∧ (K i).val≤lo))
def degreeLabels (K : Fin k→Fin q) : List (Fin q) :=
  (List.finRange q).filter (fun a=>decide (∃ i, K i=a))
def basicIneqRows (K : Fin k→Fin q) (D : Finset (Fin k)) (U : Fin k→ℕ)
    (need : ℕ) : List (TypedRow k q) :=
  (List.finRange k).flatMap (fun i =>
    (if i∈D then [(weightedTerms q (fun j=>(K j).val) need i,0)] else []) ++
    [(diagTerms q U i,0)] ++
    ((List.finRange k).filter (fun j=>decide (i<j))).flatMap (fun j=>[(offTerms q U i j,0),(offTerms q U j i,0)]))
def cycleIneqRows (K : Fin k→Fin q) (D : Finset (Fin k)) (dMax m : ℕ) : List (TypedRow k q) :=
  [2,3,4,dMax].flatMap (fun lo =>
    (degreeLabels K).map (fun h=>(cycleTerms q (cycleSet K D lo h.val),if lo=dMax then (m:ℤ)-2 else (m:ℤ)-1)))
def equalityRows (K : Fin k→Fin q) (D : Finset (Fin k)) (i0 : Fin k)
    (dSize lSize e need : ℕ) : List (TypedRow k q) :=
  [(groupTerms q D,(dSize:ℤ)),(groupTerms q Dᶜ,(lSize:ℤ)),(totalTerms q (fun j=>(K j).val),2*(e:ℤ))] ++
  (List.finRange k).map (fun i=>(degreeTerms q (fun j=>(K j).val) i,0)) ++
  [(pairTotalTerms q need i0,0)] ++
  ((List.finRange q).filter (fun a=>decide (0<a.val))).map (fun a=>(pairMarginalTerms q need K i0 a,0))
def typedRows (K : Fin k→Fin q) (D : Finset (Fin k)) (U : Fin k→ℕ)
    (i0 : Fin k) (dMax dSize lSize m e need : ℕ) : List (TypedRow k q) :=
  let Q := equalityRows K D i0 dSize lSize e need
  basicIneqRows K D U need ++ cycleIneqRows K D dMax m ++ Q ++ Q.map (fun r=>(negateTerms r.1,-r.2))
def numericRows (need : ℕ) (r : List (TypedRow k q)) : List NumericRow :=
  r.map (fun t=>(normalizeTerms (encodeTerms need t.1),t.2))
theorem cycleSetContainsD (K : Fin k→Fin q) (D : Finset (Fin k)) (dMax h : ℕ)
    (hD : ∀ i∈D,(K i).val≤dMax) :
    D⊆cycleSet K D dMax h := by
  intro i hi
  simp [cycleSet,hi,hD i hi]
theorem numericRowSound (need : ℕ) (f : GVar k q→ℤ) (r : TypedRow k q)
    (h : ∀ t∈r.1,t.1∈columnRoster k q need) :
    sparseEval (numericValues need f) (normalizeTerms (encodeTerms need r.1))=termEval f r.1 := by
  rw [normalizeTermsEval,encodeTermsSound _ _ _ h]
#print axioms cycleSetContainsD
#print axioms numericRowSound
end GraphClassRows

namespace GraphClassRows
variable {k q : ℕ}
def rowSupported (need : ℕ) (r : TypedRow k q) : Prop :=
  ∀ t∈r.1,t.1∈columnRoster k q need
theorem basicIneqRowsSupported (K : Fin k→Fin q) (D : Finset (Fin k))
    (U : Fin k→ℕ) (need : ℕ) (r : TypedRow k q) (hr : r∈basicIneqRows K D U need) :
    rowSupported need r := by
  unfold basicIneqRows at hr
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hr
  simp only [List.mem_append,List.mem_singleton] at hi
  rcases hi with (hw|hd)|ho
  · by_cases hD : i∈D
    · simp [hD] at hw
      subst r
      exact weightedTermsMem q need _ _
    · simp [hD] at hw
  · subst r
    exact diagTermsMem q need _ _
  · obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp ho
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl
    · exact offTermsMem q need _ _ _
    · exact offTermsMem q need _ _ _
theorem cycleIneqRowsSupported (K : Fin k→Fin q) (D : Finset (Fin k))
    (dMax m need : ℕ) (r : TypedRow k q) (hr : r∈cycleIneqRows K D dMax m) :
    rowSupported need r := by
  obtain ⟨lo,_,hlo⟩ := List.mem_flatMap.mp hr
  obtain ⟨h,_,rfl⟩ := List.mem_map.mp hlo
  exact cycleTermsMem q need _
theorem equalityRowsSupported (K : Fin k→Fin q) (D : Finset (Fin k)) (i0 : Fin k)
    (dSize lSize e need : ℕ) (r : TypedRow k q) (hr : r∈equalityRows K D i0 dSize lSize e need) :
    rowSupported need r := by
  simp only [equalityRows,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,List.mem_map] at hr
  rcases hr with ((h|hd)|ht)|hm
  · rcases h with rfl|rfl|rfl
    · exact groupTermsMem q need _
    · exact groupTermsMem q need _
    · exact totalTermsMem q need _
  · obtain ⟨i,_,rfl⟩ := hd
    exact degreeTermsMem q need (fun j=>(K j).val) i
  · subst r
    exact pairTotalTermsMem q need _
  · obtain ⟨a,_,rfl⟩ := hm
    exact pairMarginalTermsMem q need _ _ _
theorem typedRowsSupported (K : Fin k→Fin q) (D : Finset (Fin k)) (U : Fin k→ℕ)
    (i0 : Fin k) (dMax dSize lSize m e need : ℕ) (r : TypedRow k q)
    (hr : r∈typedRows K D U i0 dMax dSize lSize m e need) : rowSupported need r := by
  simp only [typedRows,List.mem_append,List.mem_map] at hr
  rcases hr with ((ha|hc)|hq)|hn
  · exact basicIneqRowsSupported K D U need r ha
  · exact cycleIneqRowsSupported K D dMax m need r hc
  · exact equalityRowsSupported K D i0 dSize lSize e need r hq
  · obtain ⟨u,hu,rfl⟩ := hn
    exact negateTermsMem need u.1 (equalityRowsSupported K D i0 dSize lSize e need u hu)
#print axioms basicIneqRowsSupported
#print axioms cycleIneqRowsSupported
#print axioms equalityRowsSupported
#print axioms typedRowsSupported
end GraphClassRows

namespace GraphClassRows
variable {n k q : ℕ}
def rowSat (f : GVar k q→ℤ) (r : TypedRow k q) : Prop :=
  termEval f r.1≤r.2
def rowEq (f : GVar k q→ℤ) (r : TypedRow k q) : Prop :=
  termEval f r.1=r.2
theorem basicIneqRowsSat (A : Fin n→Fin n→Bool) (C : Fin n→Fin k) (T : Fin q→Fin q→ℕ)
    (K : Fin k→Fin q) (D : Finset (Fin k)) (U : Fin k→ℕ) (need : ℕ)
    (hs : ∀ x y,A x y=A y x)
    (hW : ∀ i∈D,need*classCount C i≤∑ j,((if i=j then 2 else 1)*classEdgeCount A C i j)*(K j).val)
    (hDiag : ∀ i,2*classEdgeCount A C i i+classCount C i≤U i*classCount C i)
    (hOff : ∀ i j,i≠j → classEdgeCount A C i j≤classCount C i*U j)
    (r : TypedRow k q) (hr : r∈basicIneqRows K D U need) :
    rowSat (fun v=>(gVal A C T v:ℤ)) r := by
  unfold basicIneqRows at hr
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hr
  simp only [List.mem_append,List.mem_singleton] at hi
  rcases hi with (hw|hd)|ho
  · by_cases hD : i∈D
    · simp [hD] at hw
      subst r
      exact weightedTermsEval A C T (fun j=>(K j).val) need i hs (hW i hD)
    · simp [hD] at hw
  · subst r
    exact diagTermsEval A C T U i (hDiag i)
  · obtain ⟨j,hj,hh⟩ := List.mem_flatMap.mp ho
    have hij : i<j := of_decide_eq_true (List.mem_filter.mp hj).2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hh
    rcases hh with rfl|rfl
    · exact offTermsEval A C T U i j hs (hOff i j (ne_of_lt hij))
    · exact offTermsEval A C T U j i hs (hOff j i (ne_of_gt hij))
theorem cycleIneqRowsSat (A : Fin n→Fin n→Bool) (C : Fin n→Fin k) (T : Fin q→Fin q→ℕ)
    (K : Fin k→Fin q) (D : Finset (Fin k)) (dMax m : ℕ)
    (hD : ∀ i∈D,(K i).val≤dMax)
    (hWeak : ∀ S : Finset (Fin k),(classUpperTally A C S:ℤ)-(∑ i∈S,classCount C i:ℕ)≤(m:ℤ)-1)
    (hStrong : ∀ S : Finset (Fin k),D⊆S → (classUpperTally A C S:ℤ)-(∑ i∈S,classCount C i:ℕ)≤(m:ℤ)-2)
    (r : TypedRow k q) (hr : r∈cycleIneqRows K D dMax m) :
    rowSat (fun v=>(gVal A C T v:ℤ)) r := by
  obtain ⟨lo,_,hlo⟩ := List.mem_flatMap.mp hr
  obtain ⟨h,_,rfl⟩ := List.mem_map.mp hlo
  unfold rowSat
  dsimp only
  rw [cycleTermsEval]
  split
  · rename_i he
    subst lo
    exact hStrong _ (cycleSetContainsD K D dMax h.val hD)
  · exact hWeak _
theorem equalityRowsEq (A : Fin n→Fin n→Bool) (C : Fin n→Fin k) (T : Fin q→Fin q→ℕ)
    (K : Fin k→Fin q) (D : Finset (Fin k)) (i0 : Fin k) (dSize lSize e need : ℕ)
    (hs : ∀ x y,A x y=A y x)
    (hD : (∑ i∈D,classCount C i)=dSize)
    (hL : (∑ i∈Dᶜ,classCount C i)=lSize)
    (hTotal : ∑ i,(K i).val*classCount C i=2*e)
    (hDeg : ∀ i,(∑ j,(if i=j then 2 else 1)*classEdgeCount A C i j)=(K i).val*classCount C i)
    (hPair : (∑ a,∑ b,T a b)=classCount C i0)
    (hMarg : ∀ a,(∑ u,∑ v,T u v*(indicator (u=a)+indicator (v=a)))=
       ∑ j,((if i0=j then 2 else 1)*classEdgeCount A C i0 j)*indicator (K j=a))
    (hz : ∀ a b,a.val=0 ∨ b<a ∨ a.val+b.val<need → T a b=0)
    (r : TypedRow k q) (hr : r∈equalityRows K D i0 dSize lSize e need) :
    rowEq (fun v=>(gVal A C T v:ℤ)) r := by
  simp only [equalityRows,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,List.mem_map] at hr
  rcases hr with ((h|hd)|ht)|hm
  · rcases h with rfl|rfl|rfl
    · exact groupTermsEval A C T D dSize hD
    · exact groupTermsEval A C T Dᶜ lSize hL
    · exact totalTermsEval A C T (fun j=>(K j).val) e hTotal
  · obtain ⟨i,_,rfl⟩ := hd
    exact degreeTermsEval A C T (fun j=>(K j).val) i hs (hDeg i)
  · subst r
    exact pairTotalTermsEval A C T need i0 hz hPair
  · obtain ⟨a,_,rfl⟩ := hm
    exact pairMarginalTermsEval A C T need K i0 a hs hz (hMarg a)
#print axioms basicIneqRowsSat
#print axioms cycleIneqRowsSat
#print axioms equalityRowsEq
end GraphClassRows

namespace GraphClassRows
variable {n k q : ℕ}
theorem typedRowsSat (K : Fin k→Fin q) (D : Finset (Fin k)) (U : Fin k→ℕ)
    (i0 : Fin k) (dMax dSize lSize m e need : ℕ) (f : GVar k q→ℤ)
    (hA : ∀ r∈basicIneqRows K D U need,rowSat f r)
    (hC : ∀ r∈cycleIneqRows K D dMax m,rowSat f r)
    (hQ : ∀ r∈equalityRows K D i0 dSize lSize e need,rowEq f r)
    (r : TypedRow k q) (hr : r∈typedRows K D U i0 dMax dSize lSize m e need) : rowSat f r := by
  simp only [typedRows,List.mem_append,List.mem_map] at hr
  rcases hr with ((ha|hc)|hq)|hn
  · exact hA r ha
  · exact hC r hc
  · exact (hQ r hq).le
  · obtain ⟨u,hu,rfl⟩ := hn
    unfold rowSat
    dsimp only
    rw [negateTermsEval,hQ u hu]
theorem numericRowsSat (need : ℕ) (f : GVar k q→ℤ) (rows : List (TypedRow k q))
    (hMem : ∀ r∈rows,rowSupported need r) (hSat : ∀ r∈rows,rowSat f r)
    (r : NumericRow) (hr : r∈numericRows need rows) :
    sparseEval (numericValues need f) r.1≤r.2 := by
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hr
  dsimp only
  rw [numericRowSound need f u (hMem u hu)]
  exact hSat u hu
theorem numericValuesBox (need : ℕ) (f g : GVar k q→ℤ)
    (h : ∀ v,0≤f v ∧ f v≤g v) (j : ℕ) :
    0≤numericValues need f j ∧ numericValues need f j≤numericValues need g j := by
  unfold numericValues
  cases he : (columnRoster k q need)[j]? with
  | none => simp
  | some v => simpa using h v
theorem concreteNumericFeasible (A : Fin n→Fin n→Bool) (isD : Fin n→Bool)
    (dMax lMax dSize lSize m e need : ℕ) (hdMax : 2≤dMax)
    (hl : ∀ x,A x x=false) (hs : ∀ x y,A x y=A y x)
    (hconn : ∀ a b, Relation.ReflTransGen (fun a b => edgeLabel a b∈edgeSet A) a b)
    (he : (edgeSet A).card=e) (hm : e+2=n+m) (hmpos : 1≤m)
    (hD : ∑ x,indicator (isD x=true)=dSize)
    (hL : ∑ x,indicator (isD x=false)=lSize)
    (hdpos : 0<dSize)
    (hDeg : ∀ x, if isD x then 2≤d A x ∧ d A x≤dMax else 1≤d A x ∧ d A x≤lMax)
    (hNeed : ∀ x,isD x=true → need≤∑ v,indicator (A x v=true)*d A v) :
    let k := classIndexCount dMax lMax
    let q := max dMax lMax+1
    let K := classIndexDegree dMax lMax
    let D := classIndexD dMax lMax
    let U := classU D K dSize lSize e
    ∃ (i0 : Fin k) (f : ℕ→ℤ), i0.val=0 ∧
      (∀ j,0≤f j ∧ f j≤numericValues need (fun v : GVar k q=>(gBox U e dSize v:ℤ)) j) ∧
      (∀ r∈numericRows need (typedRows K D U i0 dMax dSize lSize m e need),sparseEval f r.1≤r.2) := by
  dsimp only
  obtain ⟨C,i0,hi0,hD',hL',T,hTotal,hN,hE,hDeg',hW,hDiag,hOff,hPair,hMarg,hz,hT,hWeak,hStrong⟩ :=
    concreteGraphFeasible A isD dMax lMax dSize lSize m e need hdMax hl hs hconn he hm hmpos hD hL hdpos hDeg hNeed
  let K := classIndexDegree dMax lMax
  let D := classIndexD dMax lMax
  let U := classU D K dSize lSize e
  let f := fun v => (gVal A C T v:ℤ)
  refine ⟨i0,numericValues need f,hi0,?_,?_⟩
  · apply numericValuesBox
    intro v
    change 0≤(gVal A C T v:ℤ) ∧ (gVal A C T v:ℤ)≤(gBox U e dSize v:ℤ)
    exact ⟨by positivity,by exact_mod_cast gValBox A C T U e dSize hN hE hT v⟩
  · apply numericRowsSat
    · exact typedRowsSupported K D U i0 dMax dSize lSize m e need
    · apply typedRowsSat K D U i0 dMax dSize lSize m e need f
      · exact basicIneqRowsSat A C T K D U need hs hW hDiag (fun i j h=>(hOff i j h).1)
      · exact cycleIneqRowsSat A C T K D dMax m (classIndexDegreeDBound dMax lMax) hWeak hStrong
      · exact equalityRowsEq A C T K D i0 dSize lSize e need hs hD' hL' hTotal hDeg' hPair hMarg hz
#print axioms typedRowsSat
#print axioms numericRowsSat
#print axioms numericValuesBox
#print axioms concreteNumericFeasible
end GraphClassRows

namespace GraphClassRows
def packetRows (d p m rho : ℕ) : List NumericRow :=
  let dMax := m+rho
  let lMax := p+rho-1
  let K := classIndexDegree dMax lMax
  let D := classIndexD dMax lMax
  let e := d+p+rho+m-2
  let need := d+p-1
  let U := classU D K d (p+rho) e
  if h : 0<classIndexCount dMax lMax then
    numericRows need (typedRows K D U ⟨0,h⟩ dMax d (p+rho) m e need)
  else []
def packetBox (d p m rho : ℕ) : List ℤ :=
  let dMax := m+rho
  let lMax := p+rho-1
  let K := classIndexDegree dMax lMax
  let D := classIndexD dMax lMax
  let e := d+p+rho+m-2
  let U := classU D K d (p+rho) e
  (columnRoster (classIndexCount dMax lMax) (max dMax lMax+1) (d+p-1)).map
    (fun v=>(gBox U e d v:ℤ))
end GraphClassRows

namespace GraphClassRows
def packetSelected (d p m rho : ℕ) (ks : List ℕ) : ℕ × List NumericRow :=
  let dMax := m+rho
  let lMax := p+rho-1
  let K := classIndexDegree dMax lMax
  let D := classIndexD dMax lMax
  let e := d+p+rho+m-2
  let need := d+p-1
  let U := classU D K d (p+rho) e
  if h : 0<classIndexCount dMax lMax then
    let rows := typedRows K D U ⟨0,h⟩ dMax d (p+rho) m e need
    (rows.length,numericRows need (ks.map (fun i=>rows[i]!)))
  else (0,[])
end GraphClassRows

namespace GraphClassRows
variable {k q : ℕ}
theorem selectedNumericRowsSubset (need : ℕ) (rows : List (TypedRow k q))
    (ks : List ℕ) (hk : ∀ i∈ks,i<rows.length) :
    ∀ r∈numericRows need (ks.map (fun i=>rows[i]!)),r∈numericRows need rows := by
  intro r hr
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hr
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hu
  apply List.mem_map.mpr
  refine ⟨rows[i]!,?_,rfl⟩
  rw [getElem!_pos rows i (hk i hi)]
  exact List.getElem_mem (hk i hi)
theorem numericBoxList (need : ℕ) (f : GVar k q→ℤ) (j : ℕ) :
    numericValues need f j=(((columnRoster k q need).map f)[j]?).getD 0 := by
  simp [numericValues,List.getElem?_map]
#print axioms selectedNumericRowsSubset
#print axioms numericBoxList
end GraphClassRows

namespace GraphClassRows
variable {n : ℕ}
theorem packetSelectedFeasible (A : Fin n→Fin n→Bool) (isD : Fin n→Bool)
    (d p m rho : ℕ) (ks : List ℕ)
    (hMax : 2≤m+rho)
    (hl : ∀ x,A x x=false) (hs : ∀ x y,A x y=A y x)
    (hconn : ∀ a b, Relation.ReflTransGen (fun a b => edgeLabel a b∈edgeSet A) a b)
    (he : (edgeSet A).card=d+p+rho+m-2) (hm : d+p+rho+m-2+2=n+m) (hmpos : 1≤m)
    (hD : ∑ x,indicator (isD x=true)=d)
    (hL : ∑ x,indicator (isD x=false)=p+rho)
    (hdpos : 0<d)
    (hDeg : ∀ x, if isD x then 2≤GraphClassRows.d A x ∧ GraphClassRows.d A x≤m+rho else
      1≤GraphClassRows.d A x ∧ GraphClassRows.d A x≤p+rho-1)
    (hNeed : ∀ x,isD x=true → d+p-1≤∑ v,indicator (A x v=true)*GraphClassRows.d A v)
    (hks : ∀ i∈ks,i<(packetSelected d p m rho ks).1) :
    ∃ f : ℕ→ℤ, (∀ j,0≤f j ∧ f j≤((packetBox d p m rho)[j]?).getD 0) ∧
      ∀ r∈(packetSelected d p m rho ks).2,sparseEval f r.1≤r.2 := by
  obtain ⟨i0,f,hi0,hf,hr⟩ :=
    concreteNumericFeasible A isD (m+rho) (p+rho-1) d (p+rho) m
      (d+p+rho+m-2) (d+p-1) hMax hl hs hconn he hm hmpos hD hL hdpos hDeg hNeed
  have hk : 0<classIndexCount (m+rho) (p+rho-1) := by
    unfold classIndexCount
    omega
  have hi : i0=(⟨0,hk⟩ : Fin (classIndexCount (m+rho) (p+rho-1))) := Fin.ext hi0
  subst i0
  refine ⟨f,?_,?_⟩
  · intro j
    unfold packetBox
    rw [←numericBoxList]
    exact hf j
  · unfold packetSelected at hks ⊢
    simp only [dite_eq_left hk] at hks ⊢
    intro r h
    exact hr r (selectedNumericRowsSubset _ _ _ hks r h)
#print axioms packetSelectedFeasible
end GraphClassRows

namespace GraphClassRows
def insertTerm (t : ℕ×ℤ) : List (ℕ×ℤ) → List (ℕ×ℤ)
  | [] => [t]
  | u::us => if t.1≤u.1 then t::u::us else u::insertTerm t us
def sortTerms : List (ℕ×ℤ) → List (ℕ×ℤ)
  | [] => []
  | t::ts => insertTerm t (sortTerms ts)
theorem insertTermEval (f : ℕ→ℤ) (t : ℕ×ℤ) (r : List (ℕ×ℤ)) :
    sparseEval f (insertTerm t r)=t.2*f t.1+sparseEval f r := by
  induction r with
  | nil => simp [insertTerm,sparseEval]
  | cons u us ih =>
    unfold insertTerm
    split
    · rfl
    · change u.2*f u.1+sparseEval f (insertTerm t us)=t.2*f t.1+(u.2*f u.1+sparseEval f us)
      rw [ih]
      ring
theorem sortTermsEval (f : ℕ→ℤ) (r : List (ℕ×ℤ)) :
    sparseEval f (sortTerms r)=sparseEval f r := by
  induction r with
  | nil => rfl
  | cons t r ih =>
    unfold sortTerms
    rw [insertTermEval,ih]
    rfl
def normalizeFast (r : List (ℕ×ℤ)) : List (ℕ×ℤ) :=
  sortTerms (r.filter (fun t=>decide (t.2≠0)))
theorem normalizeFastEval (f : ℕ→ℤ) (r : List (ℕ×ℤ)) :
    sparseEval f (normalizeFast r)=sparseEval f r := by
  rw [normalizeFast,sortTermsEval,filterZeroEval]
def numericRowsFast {k q : ℕ} (need : ℕ) (r : List (TypedRow k q)) : List NumericRow :=
  r.map (fun t=>(normalizeFast (encodeTerms need t.1),t.2))
theorem numericRowsFastSat {k q : ℕ} (need : ℕ) (f : GVar k q→ℤ) (rows : List (TypedRow k q))
    (hMem : ∀ r∈rows,rowSupported need r) (hSat : ∀ r∈rows,rowSat f r)
    (r : NumericRow) (hr : r∈numericRowsFast need rows) :
    sparseEval (numericValues need f) r.1≤r.2 := by
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hr
  dsimp only
  rw [normalizeFastEval,encodeTermsSound _ _ _ (hMem u hu)]
  exact hSat u hu
#print axioms insertTermEval
#print axioms sortTermsEval
#print axioms normalizeFastEval
#print axioms numericRowsFastSat
end GraphClassRows

namespace GraphClassRows
def packetSelectedFast (d p m rho : ℕ) (ks : List ℕ) : ℕ × List NumericRow :=
  let dMax := m+rho
  let lMax := p+rho-1
  let K := classIndexDegree dMax lMax
  let D := classIndexD dMax lMax
  let e := d+p+rho+m-2
  let need := d+p-1
  let U := classU D K d (p+rho) e
  if h : 0<classIndexCount dMax lMax then
    let rows := typedRows K D U ⟨0,h⟩ dMax d (p+rho) m e need
    (rows.length,numericRowsFast need (ks.map (fun i=>rows[i]!)))
  else (0,[])
theorem packetSelectedFastCount (d p m rho : ℕ) (ks : List ℕ) :
    (packetSelectedFast d p m rho ks).1 = (packetSelected d p m rho ks).1 := by
  unfold packetSelectedFast packetSelected
  dsimp only
  split <;> rfl
theorem numericFastTransport {k q : ℕ} (need : ℕ) (rows : List (TypedRow k q)) (f : ℕ→ℤ)
    (h : ∀ r∈numericRows need rows,sparseEval f r.1≤r.2) :
    ∀ r∈numericRowsFast need rows,sparseEval f r.1≤r.2 := by
  intro r hr
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hr
  have h' := h (normalizeTerms (encodeTerms need u.1),u.2) (List.mem_map.mpr ⟨u,hu,rfl⟩)
  dsimp only at h' ⊢
  rw [normalizeTermsEval] at h'
  rw [normalizeFastEval]
  exact h'
theorem packetFastTransport (d p m rho : ℕ) (ks : List ℕ) (f : ℕ→ℤ)
    (h : ∀ r∈(packetSelected d p m rho ks).2,sparseEval f r.1≤r.2) :
    ∀ r∈(packetSelectedFast d p m rho ks).2,sparseEval f r.1≤r.2 := by
  unfold packetSelectedFast
  dsimp only
  split
  · rename_i hk
    unfold packetSelected at h
    dsimp only at h
    simp only [dite_eq_left hk] at h
    exact numericFastTransport _ _ f h
  · simp
#print axioms packetSelectedFastCount
#print axioms numericFastTransport
#print axioms packetFastTransport
end GraphClassRows
open GraphClassRows
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
theorem packet0Row111SelectedFast : (packetSelectedFast 80 4 53 15 [111]).2 = [([(55,-80),(140,1)],0)] := by decide +kernel
#print axioms packet0Row111SelectedFast

namespace GraphClassRows
def fastColIndex {k q : ℕ} (need : ℕ) : GVar k q → ℕ
  | .N i => i.val
  | .E i j => k + i.val*k-i.val*(i.val-1)/2+(j.val-i.val)
  | .T a b => k+k*(k+1)/2+
      ((List.range a.val).map (fun u => if u=0 then 0 else q-max u (need-u))).sum +
      (b.val-max a.val (need-a.val))
theorem fastColIndexSound {k q : ℕ} (need : ℕ)
    (h : (columnRoster k q need).map (fastColIndex need)=List.range (columnRoster k q need).length)
    (f : GVar k q→ℤ) (v : GVar k q) (hv : v∈columnRoster k q need) :
    numericValues need f (fastColIndex need v)=f v := by
  let i := indexCol need v
  have hi : i<(columnRoster k q need).length := indexColBound need v hv
  have he : (columnRoster k q need)[i]?=some v := List.getElem?_idxOf hv
  have hmap := congrArg (fun l : List ℕ=>l[i]?) h
  rw [List.getElem?_map,he,List.getElem?_range hi] at hmap
  simp only [Option.map_some,Option.some.injEq] at hmap
  rw [hmap]
  exact numericValuesIndex need f v hv
def encodeFast {k q : ℕ} (need : ℕ) (terms : List (GVar k q×ℤ)) : List (ℕ×ℤ) :=
  terms.map (fun t=>(fastColIndex need t.1,t.2))
theorem encodeFastSound {k q : ℕ} (need : ℕ)
    (h : (columnRoster k q need).map (fastColIndex need)=List.range (columnRoster k q need).length)
    (f : GVar k q→ℤ) (r : List (GVar k q×ℤ)) (hr : ∀ t∈r,t.1∈columnRoster k q need) :
    sparseEval (numericValues need f) (encodeFast need r)=termEval f r := by
  induction r with
  | nil => rfl
  | cons t r ih =>
    have ht := fastColIndexSound need h f t.1 (hr t (by simp))
    have h' : ∀ u∈r,u.1∈columnRoster k q need := fun u hu=>hr u (by simp [hu])
    simp [sparseEval,encodeFast,termEval] at ih ⊢
    rw [ht,ih (fun a b hab=>h' (a,b) hab)]
#print axioms fastColIndexSound
#print axioms encodeFastSound
end GraphClassRows
open GraphClassRows
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
theorem packet0FastIndices : (columnRoster 85 69 83).map (fastColIndex 83)=List.range (columnRoster 85 69 83).length := by decide +kernel
#print axioms packet0FastIndices

namespace GraphClassRows
theorem fastColIndexEq {k q : ℕ} (need : ℕ)
    (h : (columnRoster k q need).map (fastColIndex need)=List.range (columnRoster k q need).length)
    (v : GVar k q) (hv : v∈columnRoster k q need) : fastColIndex need v=indexCol need v := by
  let i := indexCol need v
  have hi : i<(columnRoster k q need).length := indexColBound need v hv
  have he : (columnRoster k q need)[i]?=some v := List.getElem?_idxOf hv
  have hmap := congrArg (fun l : List ℕ=>l[i]?) h
  rw [List.getElem?_map,he,List.getElem?_range hi] at hmap
  simpa using hmap
theorem encodeFastEq {k q : ℕ} (need : ℕ)
    (h : (columnRoster k q need).map (fastColIndex need)=List.range (columnRoster k q need).length)
    (r : List (GVar k q×ℤ)) (hr : ∀ t∈r,t.1∈columnRoster k q need) :
    encodeFast need r=encodeTerms need r := by
  unfold encodeFast encodeTerms
  apply List.map_congr_left
  intro t ht
  rw [fastColIndexEq need h t.1 (hr t ht)]
def numericRowsDirect {k q : ℕ} (need : ℕ) (r : List (TypedRow k q)) : List NumericRow :=
  r.map (fun t=>(normalizeFast (encodeFast need t.1),t.2))
theorem numericRowsDirectEq {k q : ℕ} (need : ℕ)
    (h : (columnRoster k q need).map (fastColIndex need)=List.range (columnRoster k q need).length)
    (r : List (TypedRow k q)) (hr : ∀ u∈r,rowSupported need u) :
    numericRowsDirect need r=numericRowsFast need r := by
  unfold numericRowsDirect numericRowsFast
  apply List.map_congr_left
  intro u hu
  rw [encodeFastEq need h u.1 (hr u hu)]
def packetSelectedDirect (d p m rho : ℕ) (ks : List ℕ) : ℕ × List NumericRow :=
  let dMax := m+rho
  let lMax := p+rho-1
  let K := classIndexDegree dMax lMax
  let D := classIndexD dMax lMax
  let e := d+p+rho+m-2
  let need := d+p-1
  let U := classU D K d (p+rho) e
  if h : 0<classIndexCount dMax lMax then
    let rows := typedRows K D U ⟨0,h⟩ dMax d (p+rho) m e need
    (rows.length,numericRowsDirect need (ks.map (fun i=>rows[i]!)))
  else (0,[])
theorem packetSelectedDirectEq (d p m rho : ℕ) (ks : List ℕ)
    (h : let k:=classIndexCount (m+rho) (p+rho-1); let q:=max (m+rho) (p+rho-1)+1; let need:=d+p-1;
      (columnRoster k q need).map (fastColIndex need)=List.range (columnRoster k q need).length)
    (hks : ∀ i∈ks,i<(packetSelectedFast d p m rho ks).1) :
    packetSelectedDirect d p m rho ks=packetSelectedFast d p m rho ks := by
  unfold packetSelectedDirect packetSelectedFast at *
  dsimp only at *
  split
  · rename_i hk
    simp only [dite_eq_left hk] at hks
    congr 1
    apply numericRowsDirectEq _ h
    intro u hu
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hu
    apply typedRowsSupported
    rw [getElem!_pos _ i (hks i hi)]
    exact List.getElem_mem _
  · rfl
#print axioms fastColIndexEq
#print axioms encodeFastEq
#print axioms numericRowsDirectEq
#print axioms packetSelectedDirectEq
end GraphClassRows

namespace GraphClassRows
theorem packetSelectedDirectAppend (d p m rho : ℕ) (ks ls : List ℕ) :
    (packetSelectedDirect d p m rho (ks++ls)).2=
      (packetSelectedDirect d p m rho ks).2++(packetSelectedDirect d p m rho ls).2 := by
  unfold packetSelectedDirect
  dsimp only
  split
  · simp [numericRowsDirect,List.map_append]
  · rfl
theorem packetSelectedDirectFlatten (d p m rho : ℕ) (ks : List ℕ) :
    (packetSelectedDirect d p m rho ks).2=ks.flatMap (fun i=>(packetSelectedDirect d p m rho [i]).2) := by
  induction ks with
  | nil =>
    unfold packetSelectedDirect
    dsimp only
    split <;> rfl
  | cons i ks ih =>
    change (packetSelectedDirect d p m rho ([i]++ks)).2=_
    rw [packetSelectedDirectAppend,ih]
    rfl
theorem packetSelectedFastCountIndependent (d p m rho : ℕ) (ks ls : List ℕ) :
    (packetSelectedFast d p m rho ks).1=(packetSelectedFast d p m rho ls).1 := by
  unfold packetSelectedFast
  dsimp only
  split <;> rfl
#print axioms packetSelectedDirectAppend
#print axioms packetSelectedDirectFlatten
#print axioms packetSelectedFastCountIndependent
end GraphClassRows
open GraphClassRows
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
theorem packet0RowCount : (packetSelectedFast 80 4 53 15 []).1=7878 := by decide +kernel
#print axioms packet0RowCount

namespace GraphClassRows
def rowCoef (r : List (ℕ×ℤ)) (j : ℕ) : ℤ :=
  (r.map (fun t=>if t.1=j then t.2 else 0)).sum
theorem sparseEvalAsSum (n : ℕ) (r : List (ℕ×ℤ)) (f : ℕ→ℤ)
    (hr : ∀ t∈r,t.1<n) :
    sparseEval f r=∑ j:Fin n,rowCoef r j.val*f j.val := by
  induction r with
  | nil => simp [sparseEval,rowCoef]
  | cons t r ih =>
    have ht := hr t (by simp)
    have hh : ∀ u∈r,u.1<n := fun u hu=>hr u (by simp [hu])
    let i : Fin n := ⟨t.1,ht⟩
    have hone : (∑ j:Fin n,(if t.1=j.val then t.2 else 0)*f j.val)=t.2*f t.1 := by
      rw [Finset.sum_eq_single i]
      · simp [i]
      · intro j _ hji
        have hne : t.1≠j.val := fun h=>hji (Fin.ext h.symm)
        simp [hne]
      · simp
    change t.2*f t.1+sparseEval f r=∑ j:Fin n,((if t.1=j.val then t.2 else 0)+rowCoef r j.val)*f j.val
    simp_rw [add_mul,Finset.sum_add_distrib]
    rw [hone,ih hh]
#print axioms sparseEvalAsSum
end GraphClassRows

namespace GraphClassRows
variable {m n : ℕ}
theorem sparseBoxLower (r B x : Fin n→ℤ)
    (hx : ∀ j,0≤x j ∧ x j≤B j) :
    ∑ j,min (r j) 0*B j≤∑ j,r j*x j := by
  apply Finset.sum_le_sum
  intro j _
  rcases hx j with ⟨h0,hB⟩
  by_cases h : r j≤0
  · rw [min_eq_left h]
    exact mul_le_mul_of_nonpos_left hB h
  · have hr : 0≤r j := by omega
    rw [min_eq_right hr,zero_mul]
    exact mul_nonneg hr h0
theorem sparseNoFeasible (rows : Fin m→NumericRow) (B : Fin n→ℤ) (y : Fin m→ℤ)
    (f : ℕ→ℤ)
    (hy : ∀ i,0≤y i)
    (hx : ∀ j : Fin n,0≤f j.val ∧ f j.val≤B j)
    (hBound : ∀ i,∀ t∈(rows i).1,t.1<n)
    (hRows : ∀ i,sparseEval f (rows i).1≤(rows i).2)
    (hCert : (∑ i,y i*(rows i).2)<∑ j : Fin n,min (∑ i,y i*rowCoef (rows i).1 j.val) 0*B j) : False := by
  have hupper : (∑ i,y i*(∑ j:Fin n,rowCoef (rows i).1 j.val*f j.val))≤∑ i,y i*(rows i).2 := by
    apply Finset.sum_le_sum
    intro i _
    rw [←sparseEvalAsSum n (rows i).1 f (hBound i)]
    exact mul_le_mul_of_nonneg_left (hRows i) (hy i)
  have heq : (∑ i,y i*(∑ j:Fin n,rowCoef (rows i).1 j.val*f j.val))=
      ∑ j:Fin n,(∑ i,y i*rowCoef (rows i).1 j.val)*f j.val := by
    simp_rw [Finset.mul_sum,Finset.sum_mul,mul_assoc]
    exact Finset.sum_comm
  have hlow := sparseBoxLower (fun j=>∑ i,y i*rowCoef (rows i).1 j.val) B (fun j=>f j.val) hx
  rw [heq] at hupper
  omega
#print axioms sparseBoxLower
#print axioms sparseNoFeasible
end GraphClassRows

namespace GraphClassRows
variable {k q : ℕ}
theorem sparseEvalAppend (f : ℕ→ℤ) (a b : List (ℕ×ℤ)) :
    sparseEval f (a++b)=sparseEval f a+sparseEval f b := by
  simp [sparseEval,List.sum_append]
def cycleCanonical (q need : ℕ) (S : Finset (Fin k)) : List (ℕ×ℤ) :=
  encodeFast need (cycleVertexTerms q S ++ cycleEdgeTerms q S)
theorem cycleCanonicalEval (q need : ℕ) (S : Finset (Fin k)) (f : ℕ→ℤ)
    (h : (columnRoster k q need).map (fastColIndex need)=List.range (columnRoster k q need).length) :
    sparseEval f (cycleCanonical q need S)=
    sparseEval f (normalizeFast (encodeTerms need (cycleTerms q S))) := by
  unfold cycleCanonical
  have hmem : ∀ t∈cycleVertexTerms q S++cycleEdgeTerms q S,t.1∈columnRoster k q need := by
    intro t ht
    exact cycleTermsMem q need S t (by simpa only [cycleTerms,List.mem_append,or_comm] using ht)
  rw [encodeFastEq need h _ hmem,normalizeFastEval]
  unfold cycleTerms encodeTerms
  simp only [List.map_append,sparseEvalAppend]
  ring
def packetCycleCanonical (d p m rho lo h : ℕ) : NumericRow :=
  let dMax:=m+rho
  let lMax:=p+rho-1
  let need:=d+p-1
  let S:=cycleSet (classIndexDegree dMax lMax) (classIndexD dMax lMax) lo h
  (cycleCanonical (max dMax lMax+1) need S,if lo=dMax then (m:ℤ)-2 else (m:ℤ)-1)
#print axioms sparseEvalAppend
#print axioms cycleCanonicalEval
end GraphClassRows

namespace GraphClassRows
variable {n : ℕ}
theorem packetAllFeasible (A : Fin n→Fin n→Bool) (isD : Fin n→Bool)
    (d p m rho : ℕ) (hMax : 2≤m+rho)
    (hl : ∀ x,A x x=false) (hs : ∀ x y,A x y=A y x)
    (hconn : ∀ a b, Relation.ReflTransGen (fun a b => edgeLabel a b∈edgeSet A) a b)
    (he : (edgeSet A).card=d+p+rho+m-2) (hm : d+p+rho+m-2+2=n+m) (hmpos : 1≤m)
    (hD : ∑ x,indicator (isD x=true)=d)
    (hL : ∑ x,indicator (isD x=false)=p+rho)
    (hdpos : 0<d)
    (hDeg : ∀ x, if isD x then 2≤GraphClassRows.d A x ∧ GraphClassRows.d A x≤m+rho else
      1≤GraphClassRows.d A x ∧ GraphClassRows.d A x≤p+rho-1)
    (hNeed : ∀ x,isD x=true → d+p-1≤∑ v,indicator (A x v=true)*GraphClassRows.d A v) :
    ∃ f : ℕ→ℤ, (∀ j,0≤f j ∧ f j≤((packetBox d p m rho)[j]?).getD 0) ∧
      ∀ r∈packetRows d p m rho,sparseEval f r.1≤r.2 := by
  obtain ⟨i0,f,hi0,hf,hr⟩ :=
    concreteNumericFeasible A isD (m+rho) (p+rho-1) d (p+rho) m
      (d+p+rho+m-2) (d+p-1) hMax hl hs hconn he hm hmpos hD hL hdpos hDeg hNeed
  have hk : 0<classIndexCount (m+rho) (p+rho-1) := by
    unfold classIndexCount
    omega
  have hi : i0=(⟨0,hk⟩ : Fin (classIndexCount (m+rho) (p+rho-1))) := Fin.ext hi0
  subst i0
  refine ⟨f,?_,?_⟩
  · intro j
    unfold packetBox
    rw [←numericBoxList]
    exact hf j
  · unfold packetRows
    dsimp only
    simp only [dite_eq_left hk]
    exact hr
theorem packetCycleCanonicalSat (d p m rho lo : ℕ)
    (h : Fin (max (m+rho) (p+rho-1)+1)) (f : ℕ→ℤ)
    (hk : 0<classIndexCount (m+rho) (p+rho-1))
    (hlo : lo∈[2,3,4,m+rho])
    (hh : h∈degreeLabels (classIndexDegree (m+rho) (p+rho-1)))
    (hIndex : let k:=classIndexCount (m+rho) (p+rho-1); let q:=max (m+rho) (p+rho-1)+1; let need:=d+p-1;
      (columnRoster k q need).map (fastColIndex need)=List.range (columnRoster k q need).length)
    (hf : ∀ r∈packetRows d p m rho,sparseEval f r.1≤r.2) :
    sparseEval f (packetCycleCanonical d p m rho lo h.val).1≤(packetCycleCanonical d p m rho lo h.val).2 := by
  let K := classIndexDegree (m+rho) (p+rho-1)
  let D := classIndexD (m+rho) (p+rho-1)
  let q := max (m+rho) (p+rho-1)+1
  let need := d+p-1
  let S := cycleSet K D lo h.val
  let b := if lo=m+rho then (m:ℤ)-2 else (m:ℤ)-1
  let r : TypedRow _ q := (cycleTerms q S,b)
  have hr : r∈cycleIneqRows K D (m+rho) m := by
    unfold cycleIneqRows
    apply List.mem_flatMap.mpr
    exact ⟨lo,hlo,List.mem_map.mpr ⟨h,hh,rfl⟩⟩
  have hMem : r∈typedRows K D (classU D K d (p+rho) (d+p+rho+m-2)) ⟨0,hk⟩ (m+rho) d (p+rho) m (d+p+rho+m-2) need := by
    unfold typedRows
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hr))
  have hnum : (normalizeTerms (encodeTerms need r.1),r.2)∈packetRows d p m rho := by
    unfold packetRows
    dsimp only
    simp only [dite_eq_left hk]
    exact List.mem_map.mpr ⟨r,hMem,rfl⟩
  have hp := hf _ hnum
  change sparseEval f (cycleCanonical q need S)≤b
  rw [cycleCanonicalEval q need S f hIndex,normalizeFastEval]
  rw [normalizeTermsEval] at hp
  exact hp
#print axioms packetAllFeasible
#print axioms packetCycleCanonicalSat
end GraphClassRows

namespace GraphClassRows
def packetEqCount (d p m rho : ℕ) : ℕ :=
  let dMax:=m+rho
  let lMax:=p+rho-1
  let K:=classIndexDegree dMax lMax
  let D:=classIndexD dMax lMax
  if h : 0<classIndexCount dMax lMax then
    (equalityRows K D ⟨0,h⟩ d (p+rho) (d+p+rho+m-2) (d+p-1)).length
  else 0
def packetEqDirect (d p m rho pos : ℕ) (neg : Bool) : NumericRow :=
  let dMax:=m+rho
  let lMax:=p+rho-1
  let K:=classIndexDegree dMax lMax
  let D:=classIndexD dMax lMax
  let need:=d+p-1
  if h : 0<classIndexCount dMax lMax then
    let r := (equalityRows K D ⟨0,h⟩ d (p+rho) (d+p+rho+m-2) need)[pos]!
    let r' := if neg then (negateTerms r.1,-r.2) else r
    (normalizeFast (encodeFast need r'.1),r'.2)
  else ([],0)
theorem packetEqDirectSat (d p m rho pos : ℕ) (neg : Bool) (f : ℕ→ℤ)
    (hk : 0<classIndexCount (m+rho) (p+rho-1))
    (hp : pos<packetEqCount d p m rho)
    (hIndex : let k:=classIndexCount (m+rho) (p+rho-1); let q:=max (m+rho) (p+rho-1)+1; let need:=d+p-1;
      (columnRoster k q need).map (fastColIndex need)=List.range (columnRoster k q need).length)
    (hf : ∀ r∈packetRows d p m rho,sparseEval f r.1≤r.2) :
    sparseEval f (packetEqDirect d p m rho pos neg).1≤(packetEqDirect d p m rho pos neg).2 := by
  let K := classIndexDegree (m+rho) (p+rho-1)
  let D := classIndexD (m+rho) (p+rho-1)
  let e := d+p+rho+m-2
  let need := d+p-1
  let U := classU D K d (p+rho) e
  let Q := equalityRows K D ⟨0,hk⟩ d (p+rho) e need
  let r := Q[pos]!
  let r' := if neg then (negateTerms r.1,-r.2) else r
  have hp' : pos<Q.length := by
    unfold packetEqCount at hp
    dsimp only at hp
    simpa only [dite_eq_left hk] using hp
  have hr : r∈Q := by
    unfold r
    rw [getElem!_pos Q pos hp']
    exact List.getElem_mem hp'
  have hr' : r'∈typedRows K D U ⟨0,hk⟩ (m+rho) d (p+rho) m e need := by
    unfold typedRows r'
    cases neg
    · exact List.mem_append_left _ (List.mem_append_right _ hr)
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨r,hr,rfl⟩)
  have hn : (normalizeTerms (encodeTerms need r'.1),r'.2)∈packetRows d p m rho := by
    unfold packetRows
    dsimp only
    simp only [dite_eq_left hk]
    exact List.mem_map.mpr ⟨r',hr',rfl⟩
  have hs := hf _ hn
  have hmem := typedRowsSupported K D U ⟨0,hk⟩ (m+rho) d (p+rho) m e need r' hr'
  unfold packetEqDirect
  dsimp only
  simp only [dite_eq_left hk]
  change sparseEval f (normalizeFast (encodeFast need r'.1))≤r'.2
  rw [normalizeFastEval,encodeFastEq need hIndex _ hmem]
  rw [normalizeTermsEval] at hs
  exact hs
#print axioms packetEqDirectSat
end GraphClassRows
open GraphClassRows
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
theorem packet0EqCount : packetEqCount 80 4 53 15=157 := by decide +kernel
#print axioms packet0EqCount

namespace GraphClassRows
theorem packetSelectedFromAll (d p m rho : ℕ) (ks : List ℕ)
    (hk : 0<classIndexCount (m+rho) (p+rho-1))
    (hks : ∀ i∈ks,i<(packetSelected d p m rho ks).1)
    (f : ℕ→ℤ) (hf : ∀ r∈packetRows d p m rho,sparseEval f r.1≤r.2) :
    ∀ r∈(packetSelected d p m rho ks).2,sparseEval f r.1≤r.2 := by
  unfold packetSelected packetRows at *
  dsimp only at *
  simp only [dite_eq_left hk] at hks hf ⊢
  intro r hr
  exact hf r (selectedNumericRowsSubset _ _ _ hks r hr)
theorem packetSelectedDirectFromAll (d p m rho : ℕ) (ks : List ℕ)
    (hk : 0<classIndexCount (m+rho) (p+rho-1))
    (hks : ∀ i∈ks,i<(packetSelectedFast d p m rho ks).1)
    (hIndex : let k:=classIndexCount (m+rho) (p+rho-1); let q:=max (m+rho) (p+rho-1)+1; let need:=d+p-1;
      (columnRoster k q need).map (fastColIndex need)=List.range (columnRoster k q need).length)
    (f : ℕ→ℤ) (hf : ∀ r∈packetRows d p m rho,sparseEval f r.1≤r.2) :
    ∀ r∈(packetSelectedDirect d p m rho ks).2,sparseEval f r.1≤r.2 := by
  have hks' : ∀ i∈ks,i<(packetSelected d p m rho ks).1 := by
    simpa only [packetSelectedFastCount] using hks
  rw [packetSelectedDirectEq d p m rho ks hIndex hks]
  exact packetFastTransport d p m rho ks f (packetSelectedFromAll d p m rho ks hk hks' f hf)
#print axioms packetSelectedFromAll
#print axioms packetSelectedDirectFromAll
end GraphClassRows

namespace GraphClassRows
def denseFrom (s : ℕ) : ℕ → List (ℕ×ℤ) → List ℤ
  | 0,_ => []
  | n+1,[] => 0::denseFrom (s+1) n []
  | n+1,t::ts => if t.1=s then t.2::denseFrom (s+1) n ts else 0::denseFrom (s+1) n (t::ts)
theorem rowCoefBelow (r : List (ℕ×ℤ)) (s : ℕ) (h : ∀ t∈r,s<t.1) :
    rowCoef r s=0 := by
  induction r with
  | nil => rfl
  | cons t ts ih =>
    have ht : t.1≠s := by have hh:=h t (by simp); omega
    have hh : ∀ u∈ts,s<u.1 := fun u hu=>h u (by simp [hu])
    simp [rowCoef,ht] at ih ⊢
    exact ih (fun a b hab=>hh (a,b) hab)
theorem denseFromSound (s n : ℕ) (r : List (ℕ×ℤ))
    (hOrder : r.Pairwise (fun x y=>x.1<y.1))
    (hStart : ∀ t∈r,s≤t.1) :
    denseFrom s n r=(List.range' s n).map (rowCoef r) := by
  induction n generalizing s r with
  | zero => rfl
  | succ n ih =>
    rw [List.range'_succ,List.map_cons]
    cases r with
    | nil =>
      simp only [denseFrom,rowCoef,List.map_nil,List.sum_nil,List.cons.injEq,true_and]
      exact ih (s+1) [] (by simp) (by simp)
    | cons t ts =>
      have ht := hStart t (by simp)
      have hp := List.pairwise_cons.mp hOrder
      unfold denseFrom
      split
      · rename_i he
        have htail : ∀ u∈ts,s+1≤u.1 := fun u hu=>by have hgt := hp.1 u hu; omega
        have hhead : rowCoef (t::ts) s=t.2 := by
          change (if t.1=s then t.2 else 0)+rowCoef ts s=t.2
          rw [ite_eq_left he,rowCoefBelow ts s (fun u hu=>by have hgt:=htail u hu; omega),add_zero]
        rw [hhead,ih (s+1) ts hp.2 htail]
        congr 1
        apply List.map_congr_left
        intro j hj
        have hj' : s+1≤j := by
          obtain ⟨i,_,heq⟩ := List.mem_range'.mp hj
          omega
        change rowCoef ts j=(if t.1=j then t.2 else 0)+rowCoef ts j
        rw [ite_eq_right (by omega : t.1≠j),zero_add]
      · rename_i hne
        have hnext : ∀ u∈t::ts,s+1≤u.1 := by
          intro u hu
          rcases List.mem_cons.mp hu with rfl|hu
          · omega
          · have hgt:=hp.1 u hu
            omega
        rw [rowCoefBelow _ s (fun u hu=>by have hh:=hnext u hu; omega),ih (s+1) (t::ts) hOrder hnext]
#print axioms rowCoefBelow
#print axioms denseFromSound
end GraphClassRows

namespace GraphClassRows
abbrev WeightedRow := ℤ×NumericRow
def weightedCoeff (rs : List WeightedRow) (j : ℕ) : ℤ :=
  (rs.map (fun r=>r.1*rowCoef r.2.1 j)).sum
def weightedDense (s n : ℕ) : List WeightedRow→List ℤ
  | [] => List.replicate n 0
  | r::rs => List.zipWith (·+·) ((denseFrom s n r.2.1).map (fun c=>r.1*c)) (weightedDense s n rs)
theorem zipSameMap {α : Type} (u v : α→ℤ) (xs : List α) :
    List.zipWith (·+·) (xs.map u) (xs.map v) = xs.map (fun x=>u x+v x) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]
theorem weightedDenseSound (s n : ℕ) (rs : List WeightedRow)
    (hOrder : ∀ r∈rs,r.2.1.Pairwise (fun a b=>a.1<b.1))
    (hStart : ∀ r∈rs,∀ t∈r.2.1,s≤t.1) :
    weightedDense s n rs=(List.range' s n).map (weightedCoeff rs) := by
  induction rs with
  | nil =>
    change List.replicate n 0=(List.range' s n).map (fun _=>0)
    induction n generalizing s with
    | zero => rfl
    | succ n ih => rw [List.range'_succ,List.map_cons,List.replicate_succ,ih (s+1) (by simp)]
  | cons r rs ih =>
    have hro := hOrder r (by simp)
    have hrs := hStart r (by simp)
    have htailO : ∀ u∈rs,u.2.1.Pairwise (fun a b=>a.1<b.1) := fun u hu=>hOrder u (by simp [hu])
    have htailS : ∀ u∈rs,∀ t∈u.2.1,s≤t.1 := fun u hu=>hStart u (by simp [hu])
    unfold weightedDense
    rw [denseFromSound s n r.2.1 hro hrs,ih htailO htailS]
    rw [List.map_map,zipSameMap]
    rfl
theorem weightedCoeffAppend (a b : List WeightedRow) (j : ℕ) :
    weightedCoeff (a++b) j=weightedCoeff a j+weightedCoeff b j := by
  simp [weightedCoeff,List.sum_append]
theorem weightedDenseAppend (s n : ℕ) (a b : List WeightedRow)
    (ho : ∀ r∈a++b,r.2.1.Pairwise (fun x y=>x.1<y.1))
    (hs : ∀ r∈a++b,∀ t∈r.2.1,s≤t.1) :
    weightedDense s n (a++b)=List.zipWith (·+·) (weightedDense s n a) (weightedDense s n b) := by
  rw [weightedDenseSound s n (a++b) ho hs,
    weightedDenseSound s n a (fun r hr=>ho r (List.mem_append_left _ hr)) (fun r hr=>hs r (List.mem_append_left _ hr)),
    weightedDenseSound s n b (fun r hr=>ho r (List.mem_append_right _ hr)) (fun r hr=>hs r (List.mem_append_right _ hr)),zipSameMap]
  apply List.map_congr_left
  intro j _
  exact weightedCoeffAppend a b j
#print axioms weightedDenseSound
#print axioms weightedCoeffAppend
#print axioms weightedDenseAppend
end GraphClassRows

namespace GraphClassRows
def ascFrom (s : ℕ) : List (ℕ×ℤ)→Bool
  | [] => true
  | t::ts => decide (s≤t.1) && ascFrom (t.1+1) ts
theorem ascFromSound (s : ℕ) (r : List (ℕ×ℤ)) (h : ascFrom s r=true) :
    r.Pairwise (fun a b=>a.1<b.1) ∧ ∀ t∈r,s≤t.1 := by
  induction r generalizing s with
  | nil => simp
  | cons t ts ih =>
    simp only [ascFrom,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨ht,hr⟩ := h
    obtain ⟨hPair,hLow⟩ := ih (t.1+1) hr
    refine ⟨List.pairwise_cons.mpr ⟨fun u hu=>by have hh:=hLow u hu; omega,hPair⟩,?_⟩
    intro u hu
    rcases List.mem_cons.mp hu with rfl|hu
    · exact ht
    · have hh:=hLow u hu
      omega
def weightedCheck (n : ℕ) (rs : List WeightedRow) : Bool :=
  rs.all (fun r=>decide (0≤r.1) && ascFrom 0 r.2.1 && r.2.1.all (fun t=>decide (t.1<n)))
theorem weightedCheckSound (n : ℕ) (rs : List WeightedRow) (h : weightedCheck n rs=true) :
    ∀ r∈rs,0≤r.1 ∧ r.2.1.Pairwise (fun a b=>a.1<b.1) ∧ ∀ t∈r.2.1,t.1<n := by
  intro r hr
  have he := List.all_eq_true.mp h r hr
  simp only [Bool.and_eq_true,decide_eq_true_eq] at he
  exact ⟨he.1.1,(ascFromSound 0 r.2.1 he.1.2).1,fun t ht=>of_decide_eq_true (List.all_eq_true.mp he.2 t ht)⟩
#print axioms ascFromSound
#print axioms weightedCheckSound
end GraphClassRows
