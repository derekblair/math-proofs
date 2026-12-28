import MathProofs.HasseJump.BagForest

/-! # Attaching a region to a bag containing its boundary

A patch covers the induced graph on an interior and an interface. Its
root must contain the interface, but may retain other vertices.
-/

namespace HasseJump.Clique.Biclique
open Finset Frontier Frontier.BagTree

variable {V : Type} [DecidableEq V] {G : V → V → Prop}
  {A B C I L R X : Finset V} {m : ℕ}

def Patch (G : V → V → Prop) (I B : Finset V) (m : ℕ) : Prop :=
  ∃ T : BagTree V, CoversRegion G T (I ∪ B) ∧ (∀ x ∈ B, x ∈ T.look []) ∧
    ∀ p, (T.look p).length ≤ m

def Sealed (G : V → V → Prop) (A C : Finset V) : Prop :=
  ∀ x ∈ A, ∀ y, G x y → y ∈ A ∪ C

theorem single (size : X.card ≤ m) : Patch G ∅ X m := by
  refine ⟨.tip X.toList,CoversRegion.tip (nodup_toList _) (by simp),
    fun _ h => mem_toList.mpr h,?_⟩
  rintro (_ | ⟨a,p⟩)
  · exact (length_toList X).le.trans size
  · exact Nat.zero_le _

theorem attach (symm : ∀ x y, G x y → G y x)
    (left : Patch G A C m) (right : Patch G R X m) (size : X.card ≤ m)
    (sep : ∀ x ∈ A, x ∉ R ∪ X) (sub : C ⊆ X) (closed : Sealed G A C) :
    Patch G (A ∪ R) X m := by
  obtain ⟨l,hl,bl,sl⟩ := left
  obtain ⟨r,hr,br,sr⟩ := right
  have cover : (A ∪ C) ∪ (R ∪ X) = (A ∪ R) ∪ X := by
    ext x
    simp only [mem_union]
    have : x ∈ C → x ∈ X := fun h => sub h
    tauto
  have reach (x : V) (h : x ∈ (A ∪ R) ∪ X) (no : x ∉ A) : x ∈ R ∪ X := by
    rw [union_assoc] at h
    exact (mem_union.mp h).resolve_left no
  refine ⟨.fork X.toList l r,?_,fun _ h => mem_toList.mpr h,?_⟩
  · refine CoversRegion.fork (X := X) (nodup_toList _) (by rw [toList_toFinset])
      subset_union_right cover ?_ ?_ hl ?_ hr ?_
    · intro x h
      obtain ⟨a,b⟩ := mem_inter.mp h
      exact sub ((mem_union.mp a).resolve_left fun e => sep x e b)
    · intro x hx y hy e
      by_cases ax : x ∈ A
      · exact .inl ⟨mem_union_left _ ax,closed x ax y e⟩
      by_cases ay : y ∈ A
      · exact .inl ⟨closed y ay x (symm x y e),mem_union_left _ ay⟩
      exact .inr ⟨reach x hx ax,reach y hy ay⟩
    · intro x h
      obtain ⟨a,b⟩ := mem_inter.mp h
      exact bl x ((mem_union.mp a).resolve_left fun e => sep x e (mem_union_right _ b))
    · exact fun x h => br x (mem_inter.mp h).2
  · rintro (_ | ⟨a,p⟩)
    · exact (length_toList X).le.trans size
    cases a
    · exact sl p
    · exact sr p

/-- The vertices first entering the interior at this node fill the
part of the new bag outside B. Both children attach to that same bag. -/
theorem combine (symm : ∀ x y, G x y → G y x)
    {D : Finset V} (left : Patch G L C m) (right : Patch G R D m)
    (lc : Sealed G L C) (rc : Sealed G R D)
    (sep : ∀ x ∈ L, x ∉ R)
    (ls : ∀ x ∈ L, x ∉ X) (rs : ∀ x ∈ R, x ∉ X)
    (cs : C ⊆ X) (ds : D ⊆ X) (bx : B ⊆ X)
    (cover : (L ∪ R) ∪ X = I ∪ B) (size : X.card ≤ m) :
    Patch G I B m := by
  have q := attach symm right (single size) size
    (fun x h => by rw [empty_union]; exact rs x h) ds rc
  rw [union_empty] at q
  have dis (x : V) (hx : x ∈ L) : x ∉ R ∪ X := by
    rw [mem_union]
    exact fun h => h.elim (sep x hx) (ls x hx)
  obtain ⟨T,full,top,small⟩ := attach symm left q size dis cs lc
  rw [cover] at full
  exact ⟨T,full,fun x h => top x (bx h),small⟩

end HasseJump.Clique.Biclique
