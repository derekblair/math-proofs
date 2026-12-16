import MathProofs.TomarPencil.DiagonalOrder

/-! The footprint lists can be read in layout order. This keeps track
of the permutation of the zeros within each multiplicity class. -/
namespace TomarPencil
open Finset Tiles

namespace Tiles
def pile (u : Profile) (p : Fin 3) (d : ℕ) : List Cell :=
  nine.filter (fun z => valAt (u z) p == d)

theorem in_pile {u : Profile} {p : Fin 3} {d : ℕ} {z : Cell} :
    z ∈ pile u p d ↔ valAt (u z) p = d := by simp [pile,nine_mem]

theorem pile_nd (u p d) : (pile u p d).Nodup := nine_nd.filter _

theorem partitioned : ∀ t ∈ remaining, ∀ p : Fin 3,
    (pile (profile t) p 0 ++ pile (profile t) p 1 ++ pile (profile t) p 2).Perm nine := by
  decide +kernel

end Tiles

namespace Board.Numbered
variable {P L : Type*} [DecidableEq P] [DecidableEq L] {u : Tiles.Profile}
  {B : Board P L} (N : B.Numbered u) {p : Fin 3} {x : Cell}

omit [DecidableEq L] in
theorem mapped (p d) :
    ((pile u p d).map N.zero).Perm (B.Z.filter fun z => B.deficit (N.packet p) z = d).toList := by
  apply (List.perm_ext_iff_of_nodup ((pile_nd ..).map N.inj) (nodup_toList _)).mpr
  intro z
  rw [List.mem_map,mem_toList,mem_filter]
  constructor
  · rintro ⟨i,k,rfl⟩
    exact ⟨N.mem i,(N.col _ _).trans (in_pile.mp k)⟩
  rintro ⟨h,k⟩
  obtain ⟨i,rfl⟩ := (N.range _).mp h
  exact ⟨i,in_pile.mpr ((N.col _ _).symm.trans k),rfl⟩

omit [DecidableEq L] in
theorem low_size (p) : (B.low (N.packet p)).card = (pile u p 0).length := by
  simpa only [low,length_toList,List.length_map] using (N.mapped p 0).length_eq.symm

omit [DecidableEq L] in
theorem blocks {s : Finset P} {r : List Cell} {l : List ℕ} {f : P → ℕ}
    (v : (r.map N.zero).Perm s.toList) (h : Set.InjOn f s)
    (n : l.Nodup) (a : l.toFinset = s.image f) :
    ∃ y, List.Perm y r ∧ y.map (f ∘ N.zero) = l := by
  apply lift_perm
  rw [← List.map_map]
  apply (v.map f).trans
  have nd : (s.toList.map f).Nodup := (nodup_toList _).map_on
    (fun _ i _ j => h (mem_toList.mp i) (mem_toList.mp j))
  apply (List.perm_ext_iff_of_nodup nd n).mpr
  intro z
  rw [← List.mem_toFinset (l := l),a]
  simp only [List.mem_map,mem_toList,mem_image]

theorem ordered (h : B.Sieved) (hx : N.zero x ∈ B.low (N.packet p))
    (V : B.View (N.packet p) (N.zero x)) :
    ∃ (l m : List Cell) (f : P → ℕ),
      (x :: l).Perm (pile u p 0) ∧ m.Perm (pile u p 1) ∧
      ((x :: l) ++ m).map (f ∘ N.zero) ∈ layouts (pile u p 0).length ∧
      (∀ z ∈ (x :: l) ++ m, V.Prints (N.zero z) (f (N.zero z))) ∧
      (∀ z ∈ (x :: l) ++ m, f (N.zero z) < 512) := by
  obtain ⟨f,f0,d,r,k⟩ := V.number h hx
  have inj : Set.InjOn f (B.multiple (N.packet p)) := by
    intro a i b j e
    exact V.unique h i (k _ i) (k _ j) (by rw [e,Nat.and_self])
  have left : Set.InjOn f (B.low (N.packet p)) := fun _ i _ j =>
    inj (mem_union_left _ i) (mem_union_left _ j)
  have right : Set.InjOn f (B.middle (N.packet p)) := fun _ i _ j =>
    inj (mem_union_right _ i) (mem_union_right _ j)
  have b : ((B.middle (N.packet p)).image f).card = 9-2*(B.low (N.packet p)).card := by
    rw [card_image_of_injOn right,h.middle_card]
  have free : ∀ i ∈ (B.middle (N.packet p)).image f, ∀ j ∈ (B.low (N.packet p)).image f,
      i &&& j ≠ i := by
    rintro _ hi _ hj e
    obtain ⟨a,i,rfl⟩ := mem_image.mp hi
    obtain ⟨c,j,rfl⟩ := mem_image.mp hj
    have eq := V.unique h (mem_union_right _ i) (k _ (mem_union_right _ i))
      (k _ (mem_union_left _ j)) e
    subst c
    exact Nat.zero_ne_one ((mem_filter.mp j).2.symm.trans (mem_filter.mp i).2)
  have bound (i : Cell) :
      (((B.low (N.packet p)).image f ∪ (B.middle (N.packet p)).image f).filter
        fun w => w.testBit i.val).card ≤ 2 := by
    rw [← image_union]
    refine (card_le_card (t := (B.ends (V.cell i)).image f) ?_).trans
      (card_image_le.trans (h.valid.edge _ _ (V.mem _)).1.le)
    intro w hw
    obtain ⟨g,z⟩ := mem_filter.mp hw
    obtain ⟨t,y,rfl⟩ := mem_image.mp g
    exact mem_image_of_mem _ ((k t y i).mp z)
  obtain ⟨v,w,t,n,j,a,c⟩ := ordered_layout
    (f0 ▸ mem_image_of_mem f hx : 273 ∈ (B.low (N.packet p)).image f)
    (card_image_of_injOn left) b
    (by rintro _ g; obtain ⟨z,y,rfl⟩ := mem_image.mp g; exact d z y)
    (by rintro _ g; obtain ⟨z,y,rfl⟩ := mem_image.mp g; exact r z y) free bound
  obtain ⟨l,o,g⟩ := N.blocks (N.mapped p 0) left n a
  obtain ⟨m,q,e⟩ := N.blocks (N.mapped p 1) right j c
  have lo (z) (i : z ∈ l) : N.zero z ∈ B.low (N.packet p) :=
    mem_filter.mpr ⟨N.mem _,(N.col _ _).trans (in_pile.mp (o.mem_iff.mp i))⟩
  have mi (z) (i : z ∈ m) : N.zero z ∈ B.middle (N.packet p) :=
    mem_filter.mpr ⟨N.mem _,(N.col _ _).trans (in_pile.mp (q.mem_iff.mp i))⟩
  cases l with
  | nil => contradiction
  | cons y l =>
    have eq := N.inj (left (lo y (List.mem_cons_self ..)) hx
      ((List.cons.inj g).1.trans f0.symm))
    subst y
    refine ⟨l,m,f,o,q,by rw [List.map_append,g,e,← N.low_size]; exact t,?_,?_⟩
    · intro z i
      exact k _ (mem_union.mpr ((List.mem_append.mp i).imp (lo _) (mi _)))
    intro z i
    rcases List.mem_append.mp i with u|u
    · exact (show ∀ a ∈ 273 :: triads, a < 512 by decide) _ (d _ (lo z u))
    exact (show ∀ a ∈ dominoes, a < 512 by decide) _ (r _ (mi z u))

end Board.Numbered
end TomarPencil
