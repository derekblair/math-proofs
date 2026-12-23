import URMBridgeQuery

namespace URMPortEncoding.Logic
open scoped Classical

variable {V L C : Type}

/-- A tagged join can write separate relations. Each channel decodes
a join instruction into its own relation on current labels. -/
abbrev Channel (L : Type) := (L → L → Prop) → (L → L → Prop)

def relation (F : Channel L) : Term V L → V → V → Prop
  | .vertex _ _ => fun _ _ => False
  | .union l r => fun x y =>
    (x ∈ l.support ∧ y ∈ l.support ∧ relation F l x y) ∨
    (x ∈ r.support ∧ y ∈ r.support ∧ relation F r x y)
  | .rename t _ => relation F t
  | .join t R => fun x y => relation F t x y ∨ F R (t.label x) (t.label y)

private def palette (t : Term V L) (a : V → Bool) : Set L :=
  {i | ∃ x ∈ t.support, a x = true ∧ t.label x = i}

private theorem palette_union {l r : Term V L} (ok : (l.union r).Valid) (a : V → Bool) :
    palette (l.union r) a = palette l a ∪ palette r a := by
  rw [Term.Valid] at ok
  ext i
  simp only [palette,Set.mem_ofPred_eq,Term.support,Set.mem_union,Term.label]
  constructor
  · rintro ⟨x,hx | hx,h,e⟩
    · exact Or.inl ⟨x,hx,h,by simpa [hx] using e⟩
    · exact Or.inr ⟨x,hx,h,by simpa [Set.disjoint_right.mp ok.1 hx] using e⟩
  · rintro (⟨x,hx,h,e⟩ | ⟨x,hx,h,e⟩)
    · exact ⟨x,Or.inl hx,h,by simp [hx,e]⟩
    · exact ⟨x,Or.inr hx,h,by simp [Set.disjoint_right.mp ok.1 hx,e]⟩

private theorem palette_rename (t : Term V L) (a : V → Bool) (f : L → L) :
    palette (t.rename f) a = f '' palette t a := by
  ext i
  simp only [palette,Set.mem_ofPred_eq,Term.support,Term.label,Function.comp_apply,Set.mem_image]
  constructor
  · rintro ⟨x,hx,h,e⟩
    exact ⟨_,⟨x,hx,h,rfl⟩,e⟩
  · rintro ⟨_,⟨x,hx,h,rfl⟩,e⟩
    exact ⟨x,hx,h,e⟩

private def hit (F : Channel L) (t : Term V L) (a b : V → Bool) :=
  ∃ x ∈ t.support, ∃ y ∈ t.support, a x = true ∧ b y = true ∧ relation F t x y

private theorem hit_union (F : Channel L) (l r : Term V L) (a b : V → Bool) :
    hit F (l.union r) a b ↔ hit F l a b ∨ hit F r a b := by
  simp only [hit,Term.support,Set.mem_union,relation]
  constructor
  · rintro ⟨x,_,y,_,hx,hy,⟨i,j,g⟩ | ⟨i,j,g⟩⟩
    · exact Or.inl ⟨x,i,y,j,hx,hy,g⟩
    · exact Or.inr ⟨x,i,y,j,hx,hy,g⟩
  · rintro (⟨x,i,y,j,hx,hy,g⟩ | ⟨x,i,y,j,hx,hy,g⟩)
    · exact ⟨x,Or.inl i,y,Or.inl j,hx,hy,Or.inl ⟨i,j,g⟩⟩
    · exact ⟨x,Or.inr i,y,Or.inr j,hx,hy,Or.inr ⟨i,j,g⟩⟩

private theorem hit_join (F : Channel L) (t : Term V L) (R : L → L → Prop) (a b : V → Bool) :
    hit F (t.join R) a b ↔ hit F t a b ∨ ∃ i ∈ palette t a, ∃ j ∈ palette t b, F R i j := by
  simp only [hit,Term.support,relation,palette,Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x,i,y,j,hx,hy,g | g⟩
    · exact Or.inl ⟨x,i,y,j,hx,hy,g⟩
    · exact Or.inr ⟨_,⟨x,i,hx,rfl⟩,_,⟨y,j,hy,rfl⟩,g⟩
  · rintro (h | ⟨_,⟨x,i,hx,rfl⟩,_,⟨y,j,hy,rfl⟩,g⟩)
    · obtain ⟨x,i,y,j,hx,hy,g⟩ := h
      exact ⟨x,i,y,j,hx,hy,Or.inl g⟩
    · exact ⟨x,i,y,j,hx,hy,Or.inr g⟩

variable [Fintype L]

noncomputable def links (F : Channel L) : Link L := fun {_C} f g => {
  State := Set L × Set L × Prop
  finite := inferInstance
  eq := inferInstance
  leaf := fun i x => ({j | f x = true ∧ i = j},{j | g x = true ∧ i = j},False)
  merge := fun s t => (s.1 ∪ t.1,s.2.1 ∪ t.2.1,s.2.2 ∨ t.2.2)
  relabel := fun h s => (h '' s.1,h '' s.2.1,s.2.2)
  add := fun R s => (s.1,s.2.1,s.2.2 ∨ ∃ i ∈ s.1, ∃ j ∈ s.2.1, F R i j)
  final := fun s => decide s.2.2 }

private theorem link_run (F : Channel L) (t : Term V L) (ok : t.Valid)
    (f g : C → Bool) (c : V → C) :
    (links F f g).run c t =
      (palette t (f ∘ c),palette t (g ∘ c),hit F t (f ∘ c) (g ∘ c)) := by
  induction t with
  | vertex x i =>
    simp [Automaton.run,links,palette,hit,Term.support,Term.label,relation]
  | union l r il ir =>
    have valid := ok
    rw [Term.Valid] at valid
    rw [Automaton.run,il valid.2.1,ir valid.2.2,palette_union ok,palette_union ok,hit_union]
    rfl
  | rename t h ih =>
    rw [Automaton.run,ih ok,palette_rename,palette_rename]
    rfl
  | join t R ih =>
    rw [Automaton.run,ih ok,hit_join]
    rfl

theorem reads_links (F : Channel L) (t : Term V L) (ok : t.Valid) (all : t.support = Set.univ) :
    Reads t (links F) (relation F t) := by
  intro C f g c
  rw [link_run F t ok]
  change decide (hit F t (f ∘ c) (g ∘ c)) = true ↔ _
  simp [hit,all]

theorem channels_unique [Fintype V] [DecidableEq V] (E M : Channel L)
    (t : Term V L) (ok : t.Valid) (all : t.support = Set.univ) (p : V → V)
    (mates : relation M t = fun x y => p x = y)
    (sym : ∀ ⦃x y⦄, relation E t x y → relation E t y x)
    (h : URMCliquePorts.IsMatching (relation E t) p) :
    let a := (bridgeQuery (links E) (links M)).compile
    a.final (a.run (fun _ => ()) t) = true ↔ UniqueMate (relation E t) p := by
  have m : Reads t (links M) (relation M t) := reads_links M t ok all
  rw [mates] at m
  exact compiled_unique ok (reads_links E t ok all) m sym h

end URMPortEncoding.Logic
