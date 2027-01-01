import MathProofs.HasseJump.BagSelectTriples

/-! # Full components by local colours and closed subsets

Inside a colour class, a cut with no outgoing edge is a union of
components. The absence of a nontrivial such cut expresses connectivity
without choosing a root or a spanning tree for the colour.
-/

namespace HasseJump.Frontier.Detour.Select.Colour
open Finset

variable {n b k : ℕ} {G : Fin n → Fin n → Bool} {U S X Y : Area n}
  {a x : Fin n} {L : Finset (Area n)}

def Closed (G : Fin n → Fin n → Bool) (U X : Area n) : Prop :=
  ∀ x ∈ X, ∀ y ∈ U, G x y = true → y ∈ X

def Touch (G : Fin n → Fin n → Bool) (X S : Area n) : Prop :=
  ∀ s ∈ S, ∃ y ∈ X, G y s = true

def Whole (G : Fin n → Fin n → Bool) (X : Area n) : Prop :=
  X.Nonempty ∧ ∀ Y ⊆ X, Closed G X Y → Y.Nonempty → Y = X

theorem Closed.link (cl : Closed G U X) (start : a ∈ X) (stop : x ∈ U)
    (path : Link G U a x) : x ∈ X := by
  by_contra out
  obtain ⟨l,r,inside⟩ := path
  obtain ⟨z,hz,w,hw,edge,pos⟩ := Guide.Route.exit r start out
  exact hw (cl z hz w (pos.elim (inside w) (fun e => e ▸ stop)) edge)

theorem Closed.contains (cl : Closed G U X) (start : a ∈ X) (ma : a ∈ U) :
    liveSide G U a ⊆ X := by
  intro y hy
  obtain ⟨my,eq | path⟩ := (mem_liveSide ma).mp hy
  · exact eq ▸ start
  exact cl.link start my path

theorem liveSide_closed (ma : a ∈ U) : Closed G U (liveSide G U a) := by
  intro y hy z hz e
  obtain ⟨my,eq | path⟩ := (mem_liveSide ma).mp hy
  · exact (mem_liveSide ma).mpr ⟨hz,.inr (Link.edge (eq ▸ e))⟩
  exact (mem_liveSide ma).mpr ⟨hz,.inr (path.trans (Link.edge e) my)⟩

theorem liveSide_whole (sym : ∀ x y, G x y = G y x) (ma : a ∈ U) :
    Whole G (liveSide G U a) := by
  refine ⟨⟨a,(mem_liveSide ma).mpr ⟨ma,.inl rfl⟩⟩,?_⟩
  rintro Y sub cl ⟨y,hy⟩
  have outer : Closed G U Y := fun v hv w hw e =>
    cl v hv w (liveSide_closed ma v (sub hv) w hw e) e
  apply Subset.antisymm sub
  refine outer.contains ?_ ma
  rcases ((mem_liveSide ma).mp (sub hy)).2 with eq | path
  · exact eq ▸ hy
  exact outer.link hy ma (path.flip sym)

theorem mem_fullParts (sym : ∀ x y, G x y = G y x) :
    X ∈ fullParts G U S ↔ X ⊆ U \ S ∧ Closed G (U \ S) X ∧ Touch G X S ∧ Whole G X := by
  constructor
  · intro h
    obtain ⟨m,t⟩ := mem_filter.mp h
    obtain ⟨v,hv,rfl⟩ := mem_image.mp m
    exact ⟨fun _ h => ((mem_liveSide hv).mp h).1,liveSide_closed hv,t,liveSide_whole sym hv⟩
  rintro ⟨sub,cl,t,whole⟩
  obtain ⟨v,hv⟩ := whole.1
  have mv := sub hv
  refine mem_filter.mpr ⟨mem_image.mpr ⟨v,mv,?_⟩,t⟩
  exact whole.2 _ (cl.contains hv mv)
    (fun y hy z hz => liveSide_closed mv y hy z (sub hz))
    ⟨v,(mem_liveSide mv).mpr ⟨mv,.inl rfl⟩⟩

/-- A four-colouring includes the implicit fourth part outside all three sets.
No multiplicity is introduced by the components of this fourth part. -/
theorem mem_triples_iff (sym : ∀ x y, G x y = G y x) :
    (S,X,Y) ∈ triples G L b k U ↔
      S ⊆ U ∧ S.card ≤ k ∧ Near L b S ∧ Disjoint X Y ∧
      (X ⊆ U \ S ∧ Closed G (U \ S) X ∧ Touch G X S ∧ Whole G X) ∧
      (Y ⊆ U \ S ∧ Closed G (U \ S) Y ∧ Touch G Y S ∧ Whole G Y) := by
  rw [mem_triples,mem_screen sym,minimal_iff_sides sym,← fullParts_eq sym,near_iff,
    ← mem_fullParts sym,← mem_fullParts sym]
  constructor
  · rintro ⟨⟨⟨sub,_⟩,size,near⟩,l,r,ne⟩
    refine ⟨sub,size,near,disjoint_left.mpr ?_,l,r⟩
    intro z hz hz'
    obtain ⟨inside,c⟩ := fullParts_component l
    exact ne (Guide.sideOf_eq_of_mem sym (fun m => (mem_sdiff.mp m).2 (inside hz))
      c (fullParts_component r).2 hz hz')
  rintro ⟨sub,size,near,d,l,r⟩
  have ne : X ≠ Y := by
    obtain ⟨v,hv⟩ := ((mem_fullParts sym).mp l).2.2.2.1
    exact fun e => disjoint_left.mp d hv (e ▸ hv)
  exact ⟨⟨⟨sub,one_lt_card.mpr ⟨X,l,Y,r,ne⟩⟩,size,near⟩,l,r,ne⟩

end HasseJump.Frontier.Detour.Select.Colour
