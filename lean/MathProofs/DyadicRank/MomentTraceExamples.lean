import MathProofs.DyadicRank.MomentTraceCover

/-! Chains of row supports give dimension at most one. Another
case permits any row to have a small support or a small complement,
independently of the other rows of the rectangle. -/
namespace DyadicRank.MomentTrace
open Finset
variable {V : Type} [DecidableEq V] {v : ℕ} {F : Finset (Finset V)}

def Nested (F : Finset (Finset V)) : Prop :=
  ∀ X ∈ F, ∀ Y ∈ F, X ⊆ Y ∨ Y ⊆ X

theorem nested_vc (h : Nested F) : VC F 1 := by
  intro A ha
  refine card_le_one.mpr fun i hi j hj => ?_
  obtain ⟨X,hx,ex⟩ := ha (singleton_subset_iff.mpr hi)
  obtain ⟨Y,hy,ey⟩ := ha (singleton_subset_iff.mpr hj)
  have hix : i ∈ A ∩ X := by rw [ex]; exact mem_singleton_self _
  have hjy : j ∈ A ∩ Y := by rw [ey]; exact mem_singleton_self _
  rcases h X hx Y hy with hxy | hyx
  · have hiy : i ∈ A ∩ Y := mem_inter.mpr ⟨hi,hxy (mem_inter.mp hix).2⟩
    rw [ey] at hiy
    exact mem_singleton.mp hiy
  · have hjx : j ∈ A ∩ X := mem_inter.mpr ⟨hj,hyx (mem_inter.mp hjy).2⟩
    rw [ex] at hjx
    exact (mem_singleton.mp hjx).symm

theorem sparse_vc (h : ∀ X ∈ F, X.card ≤ v) : VC F v := by
  intro A ha
  obtain ⟨X,hx,ex⟩ := ha (Subset.refl A)
  exact (card_le_card (show A ⊆ X from fun i hi =>
    (mem_inter.mp (show i ∈ A ∩ X by rw [ex]; exact hi)).2)).trans (h X hx)

theorem dense_vc (U : Finset V) (h : ∀ X ∈ F, X ⊆ U ∧ (U \ X).card ≤ v) : VC F v := by
  intro A ha
  obtain ⟨X,hx,ex⟩ := ha (Subset.refl A)
  obtain ⟨Y,hy,ey⟩ := ha (empty_subset A)
  refine (card_le_card ?_).trans (h Y hy).2
  intro i hi
  have hiX : i ∈ A ∩ X := by rw [ex]; exact hi
  refine mem_sdiff.mpr ⟨(h X hx).1 (mem_inter.mp hiX).2,fun hiY => ?_⟩
  have hiA : i ∈ A ∩ Y := mem_inter.mpr ⟨hi,hiY⟩
  rw [ey] at hiA
  exact notMem_empty _ hiA

def Mixed (F : Finset (Finset V)) (v : ℕ) : Prop :=
  ∃ U : Finset V, ∀ X ∈ F, X ⊆ U ∧ (X.card ≤ v ∨ (U \ X).card ≤ v)

theorem mixed_cover (h : Mixed F v) : Cover F 2 v := by
  obtain ⟨U,hu⟩ := h
  let S := F.filter fun X => X.card ≤ v
  let D := F.filter fun X => (U \ X).card ≤ v
  refine ⟨{S,D},(card_insert_le S {D}).trans (Nat.succ_le_succ (card_singleton D).le),?_,?_⟩
  · intro X hx
    rcases (hu X hx).2 with hs | hd
    · exact mem_biUnion.mpr ⟨S,mem_insert_self _ _,mem_filter.mpr ⟨hx,hs⟩⟩
    · exact mem_biUnion.mpr ⟨D,mem_insert_of_mem (mem_singleton_self _),mem_filter.mpr ⟨hx,hd⟩⟩
  · intro G hg
    rcases mem_insert.mp hg with rfl | hg
    · exact sparse_vc fun _ hx => (mem_filter.mp hx).2
    · rw [mem_singleton.mp hg]
      refine dense_vc U fun X hx => ?_
      exact ⟨(hu X (mem_filter.mp hx).1).1,(mem_filter.mp hx).2⟩

theorem onCuts_map {N : V → List V} {P Q : Finset (Finset V) → Prop} {d : ℕ} {vs : List V}
    (h : onCuts N P d vs) (f : ∀ G, P G → Q G) : onCuts N Q d vs := by
  induction d generalizing vs with
  | zero => trivial
  | succ d ih =>
    rw [onCuts] at h ⊢
    obtain ⟨hx,hy,hl,hr⟩ := h
    exact ⟨f _ hx,f _ hy,ih hl,ih hr⟩

end DyadicRank.MomentTrace
