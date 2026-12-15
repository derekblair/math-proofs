import MathProofs.TomarPencil.PairDivisibility

/-! Extract compatible candidates from one successful search. After fixing
nine of them, every pivot policy can still cover the unused pairs. -/
namespace TomarPencil.TD.Skeleton
open Finset
variable {P L : Type*} [DecidableEq P] [DecidableEq L] {T : TD P L}
  {S : T.Skeleton} {F : Finset (Finset L)}

def Separate (S : T.Skeleton) (F : Finset (Finset L)) : Prop :=
  ∀ R ∈ F, ∀ R' ∈ F, ∀ p ∈ pairsOf (S.complete R), p ∈ pairsOf (S.complete R') → R = R'

theorem unpack (n : ¬ S.Rejected) :
    ∃ F ⊆ S.candidates, F.card ≤ 108 ∧ S.Separate F ∧
      ∀ p ∈ S.targets, ∃ R ∈ F, p ∈ pairsOf (S.complete R) := by
  classical
  let pivot : ExactCover.Pivot (L × L) := fun _ v => ⟨v.choose,v.choose_spec⟩
  obtain ⟨v,k⟩ := nonempty_iff_ne_empty.mpr (show S.search pivot ≠ ∅ from fun e => n ⟨pivot,e⟩)
  have extract {a b : ℕ} {B} (w : ExactCover.Pick S.pool (fun _ => 0) a B b) :
      ∃ F ⊆ S.candidates, F.card ≤ a ∧ S.Separate F ∧ F.biUnion (fun R => pairsOf (S.complete R)) = B := by
    induction w with
    | stop => exact ⟨∅,empty_subset _,by simp,by simp [Separate],by simp⟩
    | @take d M C v h sub _ ih =>
      obtain ⟨R,r,rfl⟩ := mem_image.mp h
      obtain ⟨G,g,size,z,e⟩ := ih
      have away {A p} (i : A ∈ G) (k : p ∈ pairsOf (S.complete A)) :
          p ∉ pairsOf (S.complete R) := by
        have m : p ∈ G.biUnion (fun B => pairsOf (S.complete B)) :=
          mem_biUnion.mpr ⟨A,i,k⟩
        rw [e] at m
        exact (mem_sdiff.mp m).2
      refine ⟨insert R G,insert_subset r g,
        (card_insert_le _ _).trans (Nat.succ_le_succ size),?_,?_⟩
      · intro A i B j p s t
        rcases mem_insert.mp i with rfl|ia <;> rcases mem_insert.mp j with rfl|jb
        · rfl
        · exact (away jb t s).elim
        · exact (away ia s t).elim
        exact z _ ia _ jb _ s t
      rw [biUnion_insert,e,union_sdiff_of_subset sub]
  obtain ⟨F,sub,size,h,e⟩ := extract (ExactCover.pick pivot k)
  refine ⟨F,sub,size,h,?_⟩
  intro p i
  rw [← e] at i
  exact mem_biUnion.mp i

/-- Remove every ordered pair already used, including pairs away from
the distinguished block. A legal next candidate must fit in the rest. -/
def afterNine (S : T.Skeleton) (F : Finset (Finset L)) (pivot : ExactCover.Pivot (L × L)) :=
  ExactCover.solve S.pool (fun _ => 0) pivot 99
    (S.targets \ F.biUnion fun R => pairsOf (S.complete R))

theorem afterNine_nonempty {G : Finset (Finset L)} (sub : G ⊆ S.candidates)
    (bound : G.card ≤ 108) (sep : S.Separate G)
    (hit : ∀ p ∈ S.targets, ∃ R ∈ G, p ∈ pairsOf (S.complete R))
    (fg : F ⊆ G) (nine : F.card = 9) (pivot : ExactCover.Pivot (L × L)) :
    (S.afterNine F pivot).Nonempty := by
  let used := F.biUnion fun R => pairsOf (S.complete R)
  have size : (G \ F).card ≤ 99 := by rw [card_sdiff_of_subset fg]; omega
  have ok (R) (r : R ∈ G \ F) : pairsOf (S.complete R) ⊆ S.targets \ used := by
    obtain ⟨i,j⟩ := mem_sdiff.mp r
    intro p h
    refine mem_sdiff.mpr ⟨(mem_filter.mp (sub i)).2.2 h,?_⟩
    intro k
    obtain ⟨A,a,b⟩ := mem_biUnion.mp k
    exact j ((sep _ (fg a) _ i _ b h) ▸ a)
  have part (p) (t : p ∈ S.targets \ used) :
      ∃! R, R ∈ G \ F ∧ p ∈ pairsOf (S.complete R) := by
    obtain ⟨i,j⟩ := mem_sdiff.mp t
    obtain ⟨R,r,k⟩ := hit _ i
    refine ⟨R,⟨mem_sdiff.mpr ⟨r,fun a => j (mem_biUnion.mpr ⟨R,a,k⟩)⟩,k⟩,?_⟩
    rintro A ⟨a,b⟩
    exact sep _ (mem_sdiff.mp a).1 _ r _ b k
  obtain ⟨m,hm,_⟩ := ExactCover.exhaustive S.pool (fun _ => 0) pivot
    (fun R => pairsOf (S.complete R)) (fun _ => True) (S := S.targets \ used) size
    (fun R r => ⟨mem_image.mpr ⟨R,sub (mem_sdiff.mp r).1,rfl⟩,ok R r,fun _ _ => trivial⟩) part
  exact ⟨m,hm⟩

end TomarPencil.TD.Skeleton
