import MathProofs.HasseJump.BagSelectGuided

/-! # Full components in a prefix by growth and edge tests

The ambient undeleted set is exactly the prefix minus the proposed
cut. A link to a cut vertex ends with an edge from the component.
Thus the executable census need not search lists of paths.
-/

namespace HasseJump.Frontier.Detour.Select
open Finset Patch

variable {n : ℕ} {G : Fin n → Fin n → Bool} {U S I : Area n} {a x : Fin n}

def liveSide (G : Fin n → Fin n → Bool) (I : Area n) (a : Fin n) :=
  Guide.growFrom G (univ \ I) a n

theorem mem_liveSide (ma : a ∈ I) :
    x ∈ liveSide G I a ↔ x ∈ I ∧ (x = a ∨ Link G I a x) := by
  have off : a ∉ univ \ I := fun m => (mem_sdiff.mp m).2 ma
  have eq : univ \ (univ \ I) = I := by ext y; simp
  rw [liveSide,Guide.growFrom_eq_sideOf off,mem_sideOf,eq]

theorem liveSide_eq (ma : a ∈ U \ S) : liveSide G (U \ S) a = sideOf G U S a := by
  ext y
  rw [mem_liveSide ma,mem_sideOf]

theorem touches_iff (sym : ∀ u v, G u v = G v u) (ma : a ∈ I) :
    (∃ y ∈ liveSide G I a, G y x = true) ↔ Link G I a x := by
  constructor
  · rintro ⟨y,my,e⟩
    obtain ⟨inside,eq | path⟩ := (mem_liveSide ma).mp my
    · exact Link.edge (eq ▸ e)
    exact path.trans (Link.edge e) inside
  intro link
  obtain ⟨l,r,ok⟩ := link.flip sym
  cases r with
  | edge e => exact ⟨a,(mem_liveSide ma).mpr ⟨ma,.inl rfl⟩,(sym a x).trans e⟩
  | @step _ y _ e tail =>
    obtain ⟨my,rest⟩ := List.forall_mem_cons.mp ok
    have path : Link G I y a := ⟨_,tail,rest⟩
    exact ⟨y,(mem_liveSide ma).mpr ⟨my,.inr (path.flip sym)⟩,(sym y x).trans e⟩

def fullParts (G : Fin n → Fin n → Bool) (U S : Area n) :=
  let parts := (U \ S).image (liveSide G (U \ S))
  parts.filter fun C => ∀ x ∈ S, ∃ y ∈ C, G y x = true

theorem fullParts_eq (sym : ∀ u v, G u v = G v u) : fullParts G U S = sides G U S := by
  ext C
  constructor
  · intro h
    obtain ⟨m,ok⟩ := mem_filter.mp h
    obtain ⟨v,mv,rfl⟩ := mem_image.mp m
    exact mem_image.mpr ⟨v,mem_filter.mpr ⟨mv,fun z mz =>
      linkBit_iff.mpr ((touches_iff sym mv).mp (ok z mz))⟩,(liveSide_eq mv).symm⟩
  intro h
  obtain ⟨v,m,rfl⟩ := mem_image.mp h
  obtain ⟨mv,ok⟩ := mem_filter.mp m
  rw [← liveSide_eq mv]
  exact mem_filter.mpr ⟨mem_image.mpr ⟨v,mv,rfl⟩,fun z mz =>
    (touches_iff sym mv).mpr (linkBit_iff.mp (ok z mz))⟩

end HasseJump.Frontier.Detour.Select
