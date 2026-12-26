import Mathlib

namespace FixedQuotient

variable {N X : Type*} [Group N]

def nword (n : N) : FreeGroup (N ⊕ X) := FreeGroup.of (Sum.inl n)
def xword (x : X) : FreeGroup (N ⊕ X) := FreeGroup.of (Sum.inr x)

def relations (R : Set (FreeGroup X)) (action : X → N ≃* N)
    (value : R → N) : Set (FreeGroup (N ⊕ X)) :=
  Set.range (fun i : N × N => nword i.1 * nword i.2 * (nword (i.1 * i.2))⁻¹) ∪
  Set.range (fun i : X × N =>
    (xword i.1 * nword i.2 * (xword i.1)⁻¹) * (nword (action i.1 i.2))⁻¹) ∪
  Set.range (fun r : R => FreeGroup.map Sum.inr r.val * (nword (value r))⁻¹)

variable (R : Set (FreeGroup X)) (action : X → N ≃* N) (value : R → N)

local notation "P" => PresentedGroup (relations R action value)
local notation "Q" => PresentedGroup R
local notation "pm" => PresentedGroup.mk (relations R action value)

def kernelMap : N →* P :=
  MonoidHom.mk' (fun n => pm (nword n)) (by
    intro a b
    have h := PresentedGroup.mk_eq_mk_of_mul_inv_mem (rels := relations R action value)
      (x := nword a * nword b) (y := nword (a*b))
      (Or.inl (Or.inl ⟨(a,b), rfl⟩))
    simpa only [map_mul] using h.symm)

theorem conjugation (x : X) (n : N) :
  pm (xword x) * kernelMap R action value n * (pm (xword x))⁻¹ =
      kernelMap R action value (action x n) := by
  have h := PresentedGroup.mk_eq_mk_of_mul_inv_mem (rels := relations R action value)
    (x := xword x * nword n * (xword x)⁻¹) (y := nword (action x n))
    (Or.inl (Or.inr ⟨(x,n), rfl⟩))
  simpa only [kernelMap, MonoidHom.mk'_apply, map_mul, map_inv] using h

instance kernelRangeNormal : (kernelMap R action value).range.Normal := by
  rw [← Subgroup.normalizer_eq_top_iff]
  apply top_unique
  intro g _
  refine PresentedGroup.generated_by _ _ ?_ g
  intro j
  cases j with
  | inl n =>
    exact Subgroup.le_normalizer ⟨n, rfl⟩
  | inr x =>
    apply Subgroup.mem_normalizer_iff.mpr
    intro u
    constructor
    · rintro ⟨n, rfl⟩
      exact ⟨action x n, (conjugation R action value x n).symm⟩
    · rintro ⟨n, hn⟩
      obtain ⟨n', he⟩ := (action x).surjective n
      refine ⟨n', ?_⟩
      have h := conjugation R action value x n'
      rw [he, hn] at h
      change _ * _ * _ = _ * _ * _ at h
      exact mul_left_cancel (mul_right_cancel h)

def quotientCover : Q →* (P ⧸ (kernelMap R action value).range) := by
  apply PresentedGroup.toGroup (f := fun x =>
    QuotientGroup.mk' (kernelMap R action value).range (pm (xword x)))
  intro r hr
  let z := QuotientGroup.mk' (kernelMap R action value).range
  have hg : FreeGroup.lift (fun x => z (pm (xword x))) =
      z.comp ((pm).comp (FreeGroup.map Sum.inr)) := by
    apply FreeGroup.ext_hom
    intro x
    simp [xword]
  have h := PresentedGroup.mk_eq_mk_of_mul_inv_mem (rels := relations R action value)
    (x := FreeGroup.map Sum.inr r) (y := nword (value ⟨r,hr⟩))
    (Or.inr ⟨⟨r,hr⟩, rfl⟩)
  rw [hg]
  change z (pm (FreeGroup.map Sum.inr r)) = 1
  rw [h]
  exact (QuotientGroup.eq_one_iff _).mpr ⟨value ⟨r,hr⟩, rfl⟩

theorem quotientCover_surjective : Function.Surjective (quotientCover R action value) := by
  let z := QuotientGroup.mk' (kernelMap R action value).range
  intro u
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective _ u
  change z g ∈ (quotientCover R action value).range
  change g ∈ (quotientCover R action value).range.comap z
  apply PresentedGroup.generated_by
  intro j
  cases j with
  | inl n =>
    have hn : z (pm (nword n)) = 1 := (QuotientGroup.eq_one_iff _).mpr ⟨n, rfl⟩
    change z (pm (nword n)) ∈ (quotientCover R action value).range
    rw [hn]
    exact Subgroup.one_mem _
  | inr x =>
    exact ⟨PresentedGroup.of x, PresentedGroup.toGroup.of _⟩

section Realized

variable {G : Type*} [Group G] (i : N →* G) (g : X → G)

def realize
    (ha : ∀ x n, g x * i n * (g x)⁻¹ = i (action x n))
    (hr : ∀ r : R, FreeGroup.lift g r.val = i (value r)) :
    P →* G := by
  apply PresentedGroup.toGroup (f := Sum.elim i g)
  have hl : (FreeGroup.lift (Sum.elim i g)).comp (FreeGroup.map Sum.inr) =
      FreeGroup.lift g := by
    apply FreeGroup.ext_hom
    intro x
    simp
  intro w hw
  rcases hw with (⟨⟨a,b⟩, rfl⟩ | ⟨⟨x,n⟩, rfl⟩) | ⟨r, rfl⟩
  · simp [nword]
  · simp [nword, xword, ha]
  · have ee := DFunLike.congr_fun hl r.val
    simp only [MonoidHom.comp_apply] at ee
    simp [nword, ee, hr]

theorem realizes_extension
    (q : G →* Q) (hi : Function.Injective i) (hk : q.ker = i.range)
    (hq : ∀ x, q (g x) = PresentedGroup.of x)
    (ha : ∀ x n, g x * i n * (g x)⁻¹ = i (action x n))
    (hr : ∀ r : R, FreeGroup.lift g r.val = i (value r)) :
    Function.Bijective (realize R action value i g ha hr) := by
  let f := realize R action value i g ha hr
  let K := (kernelMap R action value).range
  let z := QuotientGroup.mk' K
  have hn (n : N) : f (kernelMap R action value n) = i n :=
    PresentedGroup.toGroup.of _
  have hx (x : X) : f (pm (xword x)) = g x :=
    PresentedGroup.toGroup.of _
  have hK : ∀ a ∈ K, (q.comp f) a = 1 := by
    rintro _ ⟨n, rfl⟩
    change q (f (kernelMap R action value n)) = 1
    rw [hn]
    exact MonoidHom.mem_ker.mp (hk.symm ▸ ⟨n, rfl⟩)
  let bar := QuotientGroup.lift K (q.comp f) hK
  have hb (a : P) : bar (z a) = q (f a) := rfl
  have hcomp : bar.comp (quotientCover R action value) = MonoidHom.id Q := by
    apply PresentedGroup.ext
    intro x
    change bar (z (pm (xword x))) = PresentedGroup.of x
    rw [hb, hx, hq]
  have hrinv (x : Q) : bar (quotientCover R action value x) = x :=
    DFunLike.congr_fun hcomp x
  have hbinj : Function.Injective bar := by
    intro a b hab
    obtain ⟨x, rfl⟩ := quotientCover_surjective R action value a
    obtain ⟨y, rfl⟩ := quotientCover_surjective R action value b
    rw [hrinv, hrinv] at hab
    rw [hab]
  have hfinj : Function.Injective f := by
    apply (MonoidHom.ker_eq_bot_iff f).mp
    apply le_antisymm _ bot_le
    intro a ha'
    have hf1 := MonoidHom.mem_ker.mp ha'
    have hz : z a = 1 := by
      apply hbinj
      rw [hb, hf1, map_one, map_one]
    obtain ⟨n, rfl⟩ := (QuotientGroup.eq_one_iff a).mp hz
    rw [hn] at hf1
    have no : n = 1 := hi (hf1.trans (map_one i).symm)
    simp [no]
  refine ⟨hfinj, ?_⟩
  intro a
  obtain ⟨b, hbq⟩ := QuotientGroup.mk'_surjective K (quotientCover R action value (q a))
  change z b = _ at hbq
  have he : q (f b) = q a := by rw [← hb, hbq, hrinv]
  have hm : a * (f b)⁻¹ ∈ q.ker := by
    apply MonoidHom.mem_ker.mpr
    simp [he]
  rw [hk] at hm
  obtain ⟨n, hnm⟩ := hm
  refine ⟨kernelMap R action value n * b, ?_⟩
  change f (kernelMap R action value n * b) = a
  rw [map_mul, hn, hnm]
  simp

/-- Every realization of the fixed action and relator data is the same
explicit presented group; no finiteness assumption is needed. -/
noncomputable def realizationIso
    (q : G →* Q) (hi : Function.Injective i) (hk : q.ker = i.range)
    (hq : ∀ x, q (g x) = PresentedGroup.of x)
    (ha : ∀ x n, g x * i n * (g x)⁻¹ = i (action x n))
    (hr : ∀ r : R, FreeGroup.lift g r.val = i (value r)) : P ≃* G :=
  MulEquiv.ofBijective (realize R action value i g ha hr)
    (realizes_extension R action value i g q hi hk hq ha hr)

end Realized

end FixedQuotient
