import MathProofs.TomarPencil.Board

/-! A full zero block in the extracted grid really gives the four radials and
nine transverse lines of the geometric concentration criterion. -/
namespace TomarPencil.Pencil
open Finset
variable {P L : Type*} [DecidableEq P] [DecidableEq L] {A : Arc P L}
variable (D : Pencil A) {p : Fin 3} {d l : L}

omit [DecidableEq L] in
theorem packet_block (hl : l ∈ D.packet p) :
    A.block l ⊆ D.edge l ∪ (D.group p false ∪ D.group p true) := by
  have post : (D.board.posts l).card = 2 ∧ ∀ b, (D.board.posts l ∩ D.group p b).card = 1 :=
    D.board_valid.coordinates p l hl
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (D.board.posts l ∩ D.group p false).card by
    rw [post.2 false]; decide)
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (D.board.posts l ∩ D.group p true).card by
    rw [post.2 true]; decide)
  obtain ⟨am,ag⟩ := mem_inter.mp ha
  obtain ⟨bm,bg⟩ := mem_inter.mp hb
  have ne := D.opposite_ne ag bg
  have eq : {a,b} = D.board.posts l :=
    eq_of_subset_of_card_le (insert_subset am (singleton_subset_iff.mpr bm)) (by simp [post.1,ne])
  intro x hx
  by_cases hz : x ∈ D.zeros
  · exact mem_union_left _ (mem_inter.mpr ⟨(A.mem_block.mp hx).1,hz⟩)
  have h : x ∈ D.board.posts l := mem_sdiff.mpr ⟨hx,hz⟩
  rw [← eq,mem_insert,mem_singleton] at h
  apply mem_union_right
  rcases h with rfl | rfl
  · exact mem_union_left _ ag
  · exact mem_union_right _ bg

theorem board_free (hn : ¬ D.Concentrated) : D.board.Free := by
  intro p U hu V hv ne h
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hv
  obtain ⟨da,za⟩ := mem_filter.mp ha
  obtain ⟨db,zb⟩ := mem_filter.mp hb
  obtain ⟨u,du,eu,mu⟩ := D.group_line p false
  obtain ⟨v,dv,ev,mv⟩ := D.group_line p true
  have zu : D.inside u = 2 := by rw [← D.mark_size,mu,side_size]
  have zv : D.inside v = 2 := by rw [← D.mark_size,mv,side_size]
  have ab : a ≠ b := fun he => ne (congrArg _ he)
  have uv : u ≠ v := by
    rintro rfl
    have := (side_injective _ _ _ _ (mu.symm.trans mv)).2
    contradiction
  have au : a ≠ u := by rintro rfl; omega
  have av : a ≠ v := by rintro rfl; omega
  have bu : b ≠ u := by rintro rfl; omega
  have bv : b ≠ v := by rintro rfl; omega
  let R := ({a,b,u,v} : Finset L)
  have radial : R ⊆ A.pencil D.o := by
    exact insert_subset da (insert_subset db (insert_subset du (singleton_subset_iff.mpr dv)))
  have rad (m) (h : m ∈ R) : D.tripleOn m ⊆ D.fan R :=
    fun _ hm => mem_insert_of_mem (mem_biUnion.mpr ⟨m,h,hm⟩)
  apply hn
  refine ⟨R,D.packet p,radial,by simp [R,ab,au,av,bu,bv,uv],
    fun _ k => (D.mem_packet.mp k).1.1,D.packet_size p,?_,?_,?_,?_⟩
  · apply disjoint_left.mpr
    intro m hr hk
    have t := (D.mem_packet.mp hk).1
    exact (D.exterior_of_edge t.1 (Or.inr t.2)).2 (A.mem_pencil.mp (radial hr)).2
  · intro l hl
    apply Subset.trans (D.packet_block hl)
    apply union_subset
    · exact Subset.trans (h l hl) (union_subset (rad a (by simp [R])) (rad b (by simp [R])))
    · rw [eu,ev]
      exact union_subset (rad u (by simp [R])) (rad v (by simp [R]))
  · obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (D.tripleOn a).card by rw [D.triple_size da]; decide)
    exact ⟨x,rad a (by simp [R]) hx,(mem_inter.mp (D.zero_triple ha ▸ hx)).2⟩
  · obtain ⟨i,j,ij,e⟩ := card_eq_two.mp (side_size p false)
    refine ⟨i,j,ij,u,by simp [R],?_⟩
    have eq := (D.group_eq p false ij e).symm.trans eu
    have ho := A.mem_block.mpr ⟨(A.mem_pencil.mp du).2,D.centre_mem⟩
    have f := congrArg (insert D.o) eq
    simpa [insert_erase (mem_inter.mpr ⟨D.centre i,D.centre j⟩),insert_erase ho] using f

end TomarPencil.Pencil
