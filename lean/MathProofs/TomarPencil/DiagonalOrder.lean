import MathProofs.TomarPencil.Numbered
import Mathlib.Data.Finset.Sort

/-! Put a specified zero on the diagonal. Order the three cells by
their other zero, without exchanging the row and column directions. -/
namespace TomarPencil.Board
open Finset Tiles
variable {P L : Type*} [DecidableEq P] [DecidableEq L]
  {B : Board P L} {u : Tiles.Profile} {p : Fin 3} {x : Cell}

namespace Numbered
variable (N : B.Numbered u)

omit [DecidableEq L] in
theorem mem (i : Cell) : N.zero i ∈ B.Z := (N.range _).mpr ⟨i,rfl⟩

def Sorted (x : Cell) (V : B.View p (N.zero x)) : Prop :=
  ∀ i j : Fin 3, i < j → ∀ y z, y ≠ x → z ≠ x →
    N.zero y ∈ B.ends (V.cell (atDiagonal i)) →
    N.zero z ∈ B.ends (V.cell (atDiagonal j)) → y < z

theorem sorted_view (h : B.Sieved) (hx : N.zero x ∈ B.low p) :
    ∃ V : B.View p (N.zero x), V.Axes ∧ N.Sorted x V := by
  obtain ⟨a,k⟩ := mem_filter.mp hx
  have d := h.diagonal a k
  let D := B.incident (N.zero x) p
  have other (l : ↥D) : ∃ j, j ≠ x ∧ B.ends l.val = {N.zero x,N.zero j} := by
    obtain ⟨hl,b⟩ := mem_filter.mp l.property
    obtain ⟨n,t,_⟩ := h.valid.edge _ _ hl
    obtain ⟨z,w,v,r⟩ := card_eq_two.mp n
    rw [r,mem_insert,mem_singleton] at b
    rw [r] at t ⊢
    rcases b with rfl|rfl
    · obtain ⟨j,rfl⟩ := (N.range _).mp (t (mem_insert_of_mem (mem_singleton_self _)))
      exact ⟨j,fun e => v (congrArg _ e.symm),rfl⟩
    obtain ⟨j,rfl⟩ := (N.range _).mp (t (mem_insert_self _ _))
    exact ⟨j,fun e => v (congrArg _ e),by ext u; simp [or_comm]⟩
  choose f nf ef using other
  have inj : Function.Injective f := by
    intro i j e
    have distinct := N.inj.ne (nf i).symm
    have c := (h.valid.edge _ _ (d.sub i.property)).2.2
    rw [ef] at c
    apply Subtype.ext
    apply (h.valid.complete _ a _ (N.mem (f i)) distinct
      (c _ (mem_insert_self ..) _ (mem_insert_of_mem (mem_singleton_self _)) distinct)).unique
    · exact ⟨⟨_,d.sub i.property⟩,by rw [ef]; simp,by rw [ef]; simp⟩
    exact ⟨⟨_,d.sub j.property⟩,by rw [ef]; simp,by rw [ef,e]; simp⟩
  let s := univ.image f
  have size : s.card = 3 := by
    rw [show s = univ.image f from rfl,card_image_of_injective _ inj,card_univ,Fintype.card_coe]
    exact d.size
  choose g hg using fun i => (mem_image.mp (s.orderEmbOfFin_mem size i))
  have mono : StrictMono (f ∘ g) := by
    intro i j t
    simp only [Function.comp_apply,(hg _).2]
    exact (s.orderEmbOfFin size).strictMono t
  have bij : Function.Bijective g := by
    apply (Fintype.bijective_iff_injective_and_card g).mpr
    exact ⟨fun _ _ e => mono.injective (congrArg f e),by rw [Fintype.card_fin,Fintype.card_coe]; exact d.size.symm⟩
  obtain ⟨V,v,t⟩ := h.arranged a k (Equiv.ofBijective g bij)
  refine ⟨V,v,?_⟩
  intro i j b y z ny nz hy hz
  have eq (i) : B.ends (V.cell (atDiagonal i)) = {N.zero x,N.zero (f (g i))} := by
    rw [t]
    exact ef (g i)
  rw [eq,mem_insert,mem_singleton] at hy hz
  rw [N.inj (hy.resolve_left (N.inj.ne ny)),N.inj (hz.resolve_left (N.inj.ne nz))]
  exact mono b

end Numbered
end TomarPencil.Board
