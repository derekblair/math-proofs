import MathProofs.TomarPencil.Objects

/-! Every abstract projected cover partitions the finite set of tagged objects
into rows belonging to the generated pool. -/
namespace TomarPencil.Board.Cover
open Finset
variable {P L : Type*} [DecidableEq P] [DecidableEq L] {B : Board P L} {i : Fin 4}
variable (C : B.Cover i) {x : P}

def takes (x : P) : Object P L → Prop
  | .inl (p,l) => C.pick x p l
  | .inr (p,u,z) => C.fill x p u z

noncomputable def bundle (x : P) := by
  classical
  exact (B.objects i).filter (C.takes x)

theorem mem_bundle {o} : o ∈ C.bundle x ↔ o ∈ B.objects i ∧ C.takes x o := by
  classical
  exact mem_filter

theorem bundle_in (hx : x ∈ C.rows) : C.bundle x ∈ B.poolRows i := by
  choose g hg using fun p => (C.one_cell x hx p).exists
  choose f hf using fun p => (C.one_slot x hx p).exists
  let F : Fin 3 → Choice P L := fun p => (g p,f p)
  have e : C.bundle x = pack F := by
    ext o
    rw [C.mem_bundle]
    rcases o with ⟨p,l⟩ | ⟨p,u,z⟩
    · rw [B.cell]
      simp only [takes,pack,mem_biUnion,mem_univ,true_and,mem_insert,Sum.inl.injEq,
        Prod.mk.injEq,mem_singleton,reduceCtorEq,or_false,F]
      constructor
      · exact fun h => ⟨p,rfl,(C.one_cell _ hx _).unique h.2 (hg p)⟩
      rintro ⟨_,rfl,rfl⟩
      exact ⟨C.pick_in _ hx _ _ (hg p),hg p⟩
    rw [B.slot,B.mem_slots]
    simp only [takes,pack,mem_biUnion,mem_univ,true_and,mem_insert,Sum.inr.injEq,
      Prod.mk.injEq,mem_singleton,reduceCtorEq,false_or,F]
    constructor
    · exact fun h => ⟨p,rfl,(C.one_slot _ hx _).unique (y₁ := (u,z)) h.2 (hf p)⟩
    rintro ⟨_,rfl,k⟩
    have t : C.fill x p u z := by
      change C.fill x p (u,z).1 (u,z).2
      rw [k]
      exact hf p
    exact ⟨C.fill_in _ hx _ _ _ t,t⟩
  rw [e]
  apply B.pack_mem
  · exact fun p => mem_product.mpr ⟨C.pick_in _ hx _ _ (hg p),
      (B.mem_slots i).mpr (C.fill_in _ hx _ _ _ (hf p))⟩
  · exact fun p q n => ⟨C.cells_disjoint _ hx p q _ _ n (hg p) (hg q),
      C.slots_disjoint _ hx p q _ _ _ _ n (hf p) (hf q)⟩
  exact fun p q => C.avoid _ hx p q _ _ _ (hg p) (hf q)

theorem partition (o) (ho : o ∈ B.objects i) : ∃! x, x ∈ C.rows ∧ o ∈ C.bundle x := by
  simp only [C.mem_bundle,ho,true_and]
  rcases o with ⟨p,l⟩ | ⟨p,u,z⟩
  · exact C.all_cells _ _ ((B.cell i).mp ho)
  exact C.all_slots _ _ _ ((B.mem_slots i).mp ((B.slot i).mp ho))

end TomarPencil.Board.Cover
