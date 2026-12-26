import MathProofs.URMTreewidth.Reduction

/-! # Thin Hitting Set as a maximum induced DAG

One optional column in each row describes a thin set. Two witnesses per row
in a set encode the two strict inequalities for that cell. Opposite arcs
ensure that a DAG can keep two witnesses only for the same present cell.
-/

namespace HasseJump.Thin
open Finset URMTreewidth

abbrev Input (q m : ℕ) := Fin m → Fin q → Option (Fin q)
abbrev Core (q : ℕ) := Fin q ⊕ Fin (q+1)
abbrev Point (q m : ℕ) := Core q ⊕ (Fin m × Fin q × Bool)
abbrev Slot (q m : ℕ) := Core q ⊕ (Fin m × Bool)

variable {q m : ℕ} (I : Input q m)

def Hits : Prop := ∃ f : Fin q → Fin q, ∀ c, ∃ r, I c r = some (f r)

/-- Absent cells get a placeholder column. Their two witnesses conflict. -/
def column (c : Fin m) (r : Fin q) := (I c r).getD r

def startAt (c : Fin m) (r : Fin q) : Bool → Core q
  | false => .inr (column I c r).castSucc
  | true => .inl r

def endAt (c : Fin m) (r : Fin q) : Bool → Core q
  | false => .inl r
  | true => .inr (column I c r).succ

def marked : Core q → Core q → Prop
  | .inr i, .inr j => i < j
  | _, _ => False

def step : Point q m → Point q m → Prop
  | .inl x, .inl y => marked x y
  | .inl x, .inr (c,r,b) => x = startAt I c r b
  | .inr (c,r,b), .inl y => endAt I c r b = y
  | .inr (c,r,b), .inr (d,s,a) => c = d ∧ (r ≠ s ∨ (b ≠ a ∧ I c r = none))

instance : DecidableRel (step I) := by
  rintro (x|⟨c,r,b⟩) (y|⟨d,s,a⟩)
  · rcases x with r | i <;> rcases y with s | j
    · exact isFalse id
    · exact isFalse id
    · exact isFalse id
    · exact inferInstanceAs (Decidable (i < j))
  · exact inferInstanceAs (Decidable (x = startAt I d s a))
  · exact inferInstanceAs (Decidable (endAt I c r b = y))
  · exact inferInstanceAs
      (Decidable (c = d ∧ (r ≠ s ∨ (b ≠ a ∧ I c r = none))))

def graph : Digraph (Point q m) where
  arcs := univ.filter fun e => step I e.1 e.2
  loopless := by
    rintro ⟨x,y⟩ h e
    change x = y at e
    subst y
    have hx : step I x x := (mem_filter.mp h).2
    rcases x with (r|i) | ⟨c,r,b⟩
    · exact hx
    · exact (lt_irrefl i) hx
    · simp [step] at hx

theorem arc (x y : Point q m) : (x,y) ∈ (graph I).arcs ↔ step I x y := by
  simp [graph]

def slot : Point q m → Slot q m
  | .inl x => .inl x
  | .inr (c,_,b) => .inr (c,b)

def quota (q m : ℕ) := 2*q + 1 + 2*m

theorem card_slot (q m : ℕ) : Fintype.card (Slot q m) = quota q m := by
  simp only [Slot,Core,quota,Fintype.card_sum,Fintype.card_prod,
    Fintype.card_fin,Fintype.card_bool]
  omega

theorem card_point (q m : ℕ) : Fintype.card (Point q m) = 2*q + 1 + m*(q*2) := by
  simp only [Point,Core,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  omega

variable {I} {U : Finset (Point q m)}

def Ranked (I : Input q m) (U : Finset (Point q m)) (f : Point q m → ℕ) :=
  ∀ x ∈ U, ∀ y ∈ U, step I x y → f x < f y

theorem dag_iff : IsInducedDAG (graph I) U ↔ ∃ f, Ranked I U f := by
  rw [isInducedDAG_iff_exists_topoOrder]
  exact ⟨fun ⟨f,h⟩ => ⟨f,fun x hx y hy e => h x y ⟨hx,hy,(arc I x y).mpr e⟩⟩,
    fun ⟨f,h⟩ => ⟨f,fun x y e => h x e.1 y e.2.1 ((arc I x y).mp e.2.2)⟩⟩

/-- The two directions of a conflict exclude its endpoints in any ranking. -/
theorem compatible {f : Point q m → ℕ} (h : Ranked I U f)
    {c : Fin m} {r s : Fin q} {b a : Bool}
    (u : Sum.inr (c,r,b) ∈ U) (v : Sum.inr (c,s,a) ∈ U) :
    r = s ∧ (b ≠ a → I c r ≠ none) := by
  have eq : r = s := by
    by_contra ne
    exact (h _ u _ v ⟨rfl,Or.inl ne⟩).not_ge (h _ v _ u ⟨rfl,Or.inl (Ne.symm ne)⟩).le
  subst s
  exact ⟨rfl,fun ne miss => (h _ u _ v ⟨rfl,Or.inr ⟨ne,miss⟩⟩).not_ge
    (h _ v _ u ⟨rfl,Or.inr ⟨ne.symm,miss⟩⟩).le⟩

theorem slot_inj (dag : IsInducedDAG (graph I) U) : Set.InjOn slot (↑U : Set (Point q m)) := by
  obtain ⟨f,h⟩ := dag_iff.mp dag
  rintro (x|⟨c,r,b⟩) hx (y|⟨d,s,a⟩) hy e
  · simp only [slot,Sum.inl.injEq] at e
    rw [e]
  · simp [slot] at e
  · simp [slot] at e
  · simp only [slot,Sum.inr.injEq,Prod.mk.injEq] at e
    obtain ⟨rfl,rfl⟩ := e
    rw [(compatible h hx hy).1]

theorem dag_bound (dag : IsInducedDAG (graph I) U) : U.card ≤ quota q m := by
  rw [← card_image_of_injOn (slot_inj dag),← card_slot]
  exact card_le_univ _

/-- At quota every core index and both slots of every set must be present. -/
theorem full (dag : IsInducedDAG (graph I) U) (size : quota q m ≤ U.card) :
    (∀ x, Sum.inl x ∈ U) ∧ ∀ c, ∃ r, Sum.inr (c,r,false) ∈ U ∧
      Sum.inr (c,r,true) ∈ U ∧ I c r ≠ none := by
  have eq : U.image slot = univ := eq_of_subset_of_card_le (subset_univ _) (by
    rw [card_univ,card_slot,card_image_of_injOn (slot_inj dag)]
    exact size)
  have all (k : Slot q m) : ∃ x ∈ U, slot x = k := by
    apply mem_image.mp
    rw [eq]
    exact mem_univ k
  have pick (c : Fin m) (b : Bool) : ∃ r, Sum.inr (c,r,b) ∈ U := by
    obtain ⟨x,hx,e⟩ := all (.inr (c,b))
    rcases x with x | ⟨d,r,a⟩
    · simp [slot] at e
    · simp only [slot,Sum.inr.injEq,Prod.mk.injEq] at e
      obtain ⟨rfl,rfl⟩ := e
      exact ⟨r,hx⟩
  constructor
  · intro x
    obtain ⟨y,hy,e⟩ := all (.inl x)
    rcases y with y | ⟨c,r,b⟩
    · simp only [slot,Sum.inl.injEq] at e
      subst y
      exact hy
    · simp [slot] at e
  · intro c
    obtain ⟨r,hr⟩ := pick c false
    obtain ⟨s,hs⟩ := pick c true
    obtain ⟨f,h⟩ := dag_iff.mp dag
    obtain ⟨rfl,ok⟩ := compatible h hr hs
    exact ⟨r,hr,hs,ok Bool.false_ne_true⟩

end HasseJump.Thin
