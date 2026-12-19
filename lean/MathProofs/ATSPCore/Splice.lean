import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Push

/-! Swapping the heads of two equally marked arcs can join two
cycles at no cost. An invariant cut is a union of whole cycles. -/
noncomputable section
namespace ATSPCore
open Finset Equiv
open scoped Classical
variable {V I : Type} [Fintype V]

def Stable (σ : Perm V) (S : Finset V) := ∀ v, σ v ∈ S ↔ v ∈ S

def Tour (σ : Perm V) := ∀ S, Stable σ S → S = ∅ ∨ S = univ

def cuts (σ : Perm V) := univ.filter (Stable σ)

def Shared (mark : V → Option I) (x y : V) :=
  ∃ i, mark x = some i ∧ mark y = some i

def Connected (mark : V → Option I) (σ : Perm V) :=
  ∀ S : Finset V, Stable σ S →
    (∀ x y, x ∈ S → y ∉ S → ¬ Shared mark x y) → S = ∅ ∨ S = univ

variable {σ : Perm V} {S T : Finset V} {x y : V}

omit [Fintype V] in
lemma Stable.sum (h : Stable σ S) (f : V → ℕ) :
    (∑ v ∈ S, f (σ v)) = ∑ v ∈ S, f v := by
  have hi : S.image σ = S := by
    ext v
    obtain ⟨u,rfl⟩ := σ.surjective v
    rw [h u,mem_image]
    exact ⟨fun ⟨_,hz,e⟩ => σ.injective e ▸ hz,fun hu => ⟨u,hu,rfl⟩⟩
  rw [← sum_image σ.injective.injOn]
  exact congrArg (fun A => ∑ v ∈ A, f v) hi

omit [Fintype V] in
lemma splice_stable (h : Stable σ S) (hx : x ∈ S) (hy : y ∉ S)
    (ht : Stable (σ * swap x y) T) : Stable σ T := by
  have reg (v : V) (a : v ≠ x) (b : v ≠ y) : σ v ∈ T ↔ v ∈ T := by
    simpa only [Perm.mul_apply,swap_apply_of_ne_of_ne a b] using ht v
  let f : V → ℕ := fun v => if v ∈ T then 1 else 0
  have he := h.sum f
  rw [← add_sum_erase S _ hx,← add_sum_erase S f hx] at he
  have hr : (∑ v ∈ S.erase x, f (σ v)) = ∑ v ∈ S.erase x, f v := by
    refine sum_congr rfl fun v hv => ?_
    obtain ⟨hv,hm⟩ := mem_erase.mp hv
    simp only [f,reg v hv (ne_of_mem_of_not_mem hm hy)]
  rw [hr] at he
  have a : σ x ∈ T ↔ x ∈ T := by
    have := add_right_cancel he
    by_cases h1 : σ x ∈ T <;> by_cases h2 : x ∈ T <;> simp_all only [f,ite_true,ite_false,iff_self,one_ne_zero,zero_ne_one]
  have b : σ x ∈ T ↔ y ∈ T := by simpa only [Perm.mul_apply,swap_apply_right] using ht y
  intro v
  by_cases vx : v = x
  · exact vx.symm ▸ a
  by_cases vy : v = y
  · subst v
    have c : σ y ∈ T ↔ x ∈ T := by simpa only [Perm.mul_apply,swap_apply_left] using ht x
    exact c.trans (a.symm.trans b)
  exact reg v vx vy

lemma splice_decreases (h : Stable σ S) (hx : x ∈ S) (hy : y ∉ S) :
    (cuts (σ * swap x y)).card < (cuts σ).card := by
  apply card_lt_card
  constructor
  · intro T ht
    exact mem_filter.mpr ⟨mem_univ _,splice_stable h hx hy (mem_filter.mp ht).2⟩
  · intro sub
    have hh := (mem_filter.mp (sub (mem_filter.mpr ⟨mem_univ S,h⟩))).2 x
    have he := hh.mpr hx
    rw [Perm.mul_apply,swap_apply_left] at he
    exact hy ((h y).mp he)

theorem splice {mark : V → Option I} {P : Perm V → Prop}
    (step : ∀ π, P π → ∀ u v, Shared mark u v → P (π * swap u v))
    (π : Perm V) (hp : P π) (hc : Connected mark π) :
    ∃ τ : Perm V, Tour τ ∧ P τ := by
  by_cases h : Tour π
  · exact ⟨π,h,hp⟩
  unfold Tour at h
  push Not at h
  obtain ⟨S,hs,hn,hu⟩ := h
  have hxy : ∃ u v, u ∈ S ∧ v ∉ S ∧ Shared mark u v := by
    by_contra! hh
    exact (hc S hs hh).elim hn.ne_empty hu
  obtain ⟨u,v,hx,hy,he⟩ := hxy
  have hconn : Connected mark (π * swap u v) :=
    fun _ ht => hc _ (splice_stable hs hx hy ht)
  exact splice step _ (step π hp u v he) hconn
termination_by (cuts π).card
decreasing_by exact splice_decreases hs hx hy

theorem tour_iff_reaches :
    Tour σ ↔ ∀ x y, ∃ n : ℕ, (σ^[n]) x = y := by
  constructor
  · intro ht u v
    let R := univ.filter (fun z => ∃ n : ℕ, (σ^[n]) u = z)
    have hu : u ∈ R := mem_filter.mpr ⟨mem_univ _,0,rfl⟩
    have e : R.image σ = R := by
      apply eq_of_subset_of_card_le _ (card_image_of_injective R σ.injective).ge
      intro z hz
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
      obtain ⟨n,rfl⟩ := (mem_filter.mp hw).2
      exact mem_filter.mpr ⟨mem_univ _,n+1,by rw [Function.iterate_succ_apply']⟩
    have hs : Stable σ R := by
      intro w
      constructor
      · intro hw
        rw [← e] at hw
        obtain ⟨z,hz,he⟩ := mem_image.mp hw
        exact σ.injective he ▸ hz
      · exact fun hw => e ▸ mem_image_of_mem σ hw
    have hv : v ∈ R := by
      rcases ht R hs with he|he
      · simp [he] at hu
      · rw [he]; exact mem_univ _
    exact (mem_filter.mp hv).2
  · intro h A hA
    by_cases he : A = ∅
    · exact .inl he
    obtain ⟨u,hu⟩ := nonempty_iff_ne_empty.mpr he
    right
    apply eq_univ_of_forall
    intro v
    obtain ⟨n,rfl⟩ := h u v
    induction n with
    | zero => exact hu
    | succ n ih => rw [Function.iterate_succ_apply',hA]; exact ih

lemma Tour.no_loop [Nontrivial V] (h : Tour σ) (v : V) : σ v ≠ v := by
  intro hv
  have hs : Stable σ {v} := by
    intro u
    simp only [mem_singleton]
    conv => lhs; rhs; rw [← hv]
    exact σ.injective.eq_iff
  obtain ⟨w,hw⟩ := exists_ne v
  exact (h _ hs).elim (by simp) (fun he => hw (mem_singleton.mp (he.symm ▸ mem_univ w)))

end ATSPCore
