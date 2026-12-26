import MathProofs.HasseJump.LinearPins

/-! # Inserting precisely the arcs incident to the new vertex -/

namespace HasseJump.Clique.Sweep
open Term

variable {V K : Type} (A : Intervals V K) (G : V → V → Prop) [DecidableRel G]

def contacts (v : V) (l : List V) : List (Option K × Option K) :=
  ((l.filter fun x => decide (G v x)).map fun x => (some (A.key v),some (A.key x))) ++
  ((l.filter fun x => decide (G x v)).map fun x => (some (A.key x),some (A.key v)))

theorem contacts_length (v : V) (l : List V) : (contacts A G v l).length ≤ 2*l.length := by
  simp only [contacts,List.length_append,List.length_map,two_mul]
  exact Nat.add_le_add (List.length_filter_le _ _) (List.length_filter_le _ _)

def NewArc (G : V → V → Prop) (v : V) (l : List V) (x y : V) :=
  G x y ∧ ((x = v ∧ y ∈ l) ∨ (x ∈ l ∧ y = v))

theorem mem_contacts (v : V) (l : List V) (p : Option K × Option K) :
    p ∈ contacts A G v l ↔
      ∃ x y, NewArc G v l x y ∧ p = (some (A.key x),some (A.key y)) := by
  simp only [contacts,List.mem_append,List.mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro (⟨y,⟨hy,e⟩,rfl⟩ | ⟨x,⟨hx,e⟩,rfl⟩)
    · exact ⟨v,y,⟨e,Or.inl ⟨rfl,hy⟩⟩,rfl⟩
    · exact ⟨x,v,⟨e,Or.inr ⟨hx,rfl⟩⟩,rfl⟩
  · rintro ⟨x,y,⟨e,h⟩,rfl⟩
    rcases h with ⟨rfl,hy⟩ | ⟨hx,rfl⟩
    · exact Or.inl ⟨_,⟨hy,e⟩,rfl⟩
    · exact Or.inr ⟨_,⟨hx,e⟩,rfl⟩

variable {A G} {v : V} {l : List V}

theorem contacts_ne (meet : A.Supports G) (irr : ∀ x, ¬ G x x)
    (p) (hp : p ∈ contacts A G v l) : p.1 ≠ p.2 := by
  obtain ⟨x,y,h,rfl⟩ := (mem_contacts _ _ _ _ _).mp hp
  have m := meet x y h.1
  intro eq
  have xy := A.separate x y m.1 m.2 (Option.some.inj eq)
  subst x
  exact irr y h.1

variable [DecidableEq V] [DecidableEq K]

omit [DecidableRel G] in
private theorem endpoints {t : Term V (Option K)} (meet : A.Supports G)
    (pins : Pins A (v :: l) t) (sorted : ∀ z ∈ l, A.lo z ≤ A.lo v)
    {x y : V} (e : NewArc G v l x y) :
    ∀ a ∈ v :: l, ∀ b ∈ v :: l,
      (t.color a,t.color b) = (some (A.key x),some (A.key y)) ↔ a = x ∧ b = y := by
  have m := meet x y e.1
  have present (u : V) (hu : u ∈ v :: l) (h : A.lo v ≤ A.hi u) :
      ∀ z ∈ v :: l, t.color z = some (A.key u) ↔ z = u := by
    apply pins u hu
    intro z hz
    rcases List.mem_cons.mp hz with eq | hz
    · rw [eq]
      exact h
    · exact (sorted z hz).trans h
  intro a ha b hb
  rw [Prod.mk.injEq]
  rcases e.2 with ⟨eq,hy⟩ | ⟨hx,eq⟩
  · subst x
    exact and_congr (present v List.mem_cons_self (A.nonempty v) a ha)
      (present y (List.mem_cons_of_mem _ hy) m.1 b hb)
  · subst y
    exact and_congr (present x (List.mem_cons_of_mem _ hx) m.2 a ha)
      (present v List.mem_cons_self (A.nonempty v) b hb)

theorem linked {t : Term V (Option K)} (meet : A.Supports G)
    (pins : Pins A (v :: l) t) (sorted : ∀ z ∈ l, A.lo z ≤ A.lo v)
    {a b : V} (ha : a ∈ v :: l) (hb : b ∈ v :: l) :
    (t.color a,t.color b) ∈ contacts A G v l ↔ NewArc G v l a b := by
  rw [mem_contacts]
  constructor
  · rintro ⟨x,y,e,eq⟩
    obtain ⟨rfl,rfl⟩ := (endpoints meet pins sorted e a ha b hb).mp eq
    exact e
  · intro e
    exact ⟨a,b,e,(endpoints meet pins sorted e a ha b hb).mpr ⟨rfl,rfl⟩⟩

end HasseJump.Clique.Sweep
