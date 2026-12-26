import MathProofs.ATSPCore.Pins
import Mathlib.Data.Finset.Option
import MathProofs.ATSPCore.Recognition

/-! For a sufficiently large core a permutation cannot consist entirely
of direct arcs. Verify both directions of the small witness reduction. -/
noncomputable section
namespace ATSPCore
open Finset Equiv
open scoped Classical
variable {V I : Type} [Fintype V] {σ : Perm V}
variable {S : Finset V} {L : ℕ} {E : V → V → Prop} {w D : V → V → ℤ}
variable {N : Network V I} {m : V → Option I}

omit [Fintype V] in
lemma starts_inside (E : V → V → Prop) (S : Finset V) (k : ℕ) : starts E S k ⊆ S := by
  cases k with
  | zero => exact Subset.rfl
  | succ => exact filter_subset _ _

lemma count_direct (h : ∀ v ∈ S, σ v ∈ S → E v (σ v)) (k : ℕ) :
    S.card ≤ (starts E S k).card + k * (univ \ S).card := by
  induction k with
  | zero => simp [starts]
  | succ k ih =>
    have sub : (starts E S k).image σ.symm ⊆ starts E S (k+1) ∪ (univ \ S) := by
      intro u hu
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
      by_cases hs : σ.symm v ∈ S
      · apply mem_union_left
        apply mem_filter.mpr
        have he : σ (σ.symm v) ∈ S := by simpa using starts_inside E S k hv
        exact ⟨hs,v,hv,by simpa using h _ hs he⟩
      · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_univ _,hs⟩)
    have hc := (card_le_card sub).trans (card_union_le ..)
    rw [card_image_of_injective _ σ.symm.injective] at hc
    rw [Nat.succ_mul]
    omega

lemma factor_exists (hd : starts E S (L+1) = ∅)
    (hbig : (L+1) * (univ \ S).card < S.card)
    (hv : (N.overlay w S E D).valid m σ) : ∃ u i, m u = some i := by
  by_contra! h
  have he (x) : m x = none := by
    cases e : m x with
    | none => rfl
    | some i => exact False.elim (h x i e)
  have direct (v) (hs : v ∈ S) (ht : σ v ∈ S) : E v (σ v) := by
    simpa [he v,Network.allowed,Network.overlay,hs,ht] using hv v
  have := count_direct direct (L+1)
  rw [hd,card_empty,zero_add] at this
  exact hbig.not_ge this

/-- A port witness specifies a small set of directed links. Each one is
realized by an unbroken physical segment between successive factor arcs. -/
def Certified (N : Network V I) (z : ℤ) :=
  ∃ (m : V → Option I) (σ : Perm V) (A : Finset I) (W : Finset (I × I)),
    N.valid m σ ∧ N.total m σ ≤ z ∧ Active m A ∧ Covered m σ ∧
    W.card ≤ A.card-1 ∧ Spans A W ∧ ∀ e ∈ W, Link m σ e.1 e.2

omit [Fintype V] in
/-- A matching of zero-price exceptions on a unit base may require
one distinct factor per exceptional arc in a pure representation. -/
theorem matching_rank {J : Type} [Fintype J] [Fintype I] (u v : J → V)
    (disj : ∀ j k, u j ≠ v k) (hd : ∀ j k, ¬ N.direct (u j) (v k))
    (hw : N.represents w) (diag : ∀ j, w (u j) (v j) = 0)
    (cross : ∀ j k, j ≠ k → 1 ≤ w (u j) (v k)) :
    Fintype.card J ≤ Fintype.card I := by
  have paid (j : J) : ∃ i, N.emit (u j) i ∧ N.accept i (v j) ∧
      N.F (u j) i + N.K i (v j) = 0 := by
    obtain ⟨o,ho,he⟩ := (hw _ _ (disj j j)).1
    cases o with
    | none => exact False.elim (hd j j ho)
    | some i => exact ⟨i,ho.1,ho.2,he.trans (diag j)⟩
  choose f a b e using paid
  apply Fintype.card_le_of_injective f
  intro j k eq
  by_contra ne
  have h₁ : 1 ≤ N.F (u j) (f k) + N.K (f k) (v k) :=
    (cross _ _ ne).trans ((hw _ _ (disj j k)).2 (some (f k)) ⟨eq ▸ a j,b k⟩)
  have h₂ : 1 ≤ N.F (u k) (f k) + N.K (f k) (v j) :=
    (cross _ _ (Ne.symm ne)).trans ((hw _ _ (disj k j)).2 (some (f k)) ⟨a k,eq ▸ b j⟩)
  have ej := e j
  rw [eq] at ej
  have ek := e k
  omega

variable [Nontrivial V]

theorem certified_iff (hd : starts E S (L+1) = ∅)
    (hbig : (L+1) * (univ \ S).card < S.card)
    (hw : (N.overlay w S E D).represents w) (z : ℤ) :
    Certified (N.overlay w S E D) z ↔ ∃ π : Perm V, Tour π ∧ tourCost w π ≤ z := by
  constructor
  · rintro ⟨m,π,A,W,hv,hc,ha,ht,_,hs,he⟩
    exact (exact_relaxation hw z).mpr ⟨m,π,hv,pinned_connected ha ht hs he,hc⟩
  · rintro ⟨π,ht,hz⟩
    obtain ⟨m,hv,_,eq⟩ := lift_tour hw ht
    obtain ⟨u,i,hi⟩ := factor_exists hd hbig hv
    let A := univ.biUnion fun v => (m v).toFinset
    have ha : Active m A := by
      intro j
      simp only [A,mem_biUnion,mem_univ,true_and,Option.mem_toFinset]
      rfl
    have hn : A.Nonempty := ⟨i,(ha _).mpr ⟨u,hi⟩⟩
    obtain ⟨W,hc,he,hs⟩ := small_witness ht ha hn
    exact ⟨m,π,A,W,hv,eq.trans_le hz,ha,ht.covered hi,hc,hs,he⟩

theorem recognized_iff {b : ℕ} (he : N.recognize w L b univ = some S)
    (hbig : (L+1) * (univ \ S).card < S.card) (z : ℤ) :
    Certified (N.canonical w S) z ↔ ∃ π : Perm V, Tour π ∧ tourCost w π ≤ z := by
  obtain ⟨_,_,hd,hv⟩ := N.success w he
  exact certified_iff hd hbig hv z

end ATSPCore
