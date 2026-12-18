import Std
namespace Adaptive

def Term (α : Type) := α → Prop
def Sat {α : Type} (f : List (Term α)) (x : α) : Prop :=
  ∃ a ∈ f, a x
def conjoin {α : Type} (A B : List (Term α)) : List (Term α) :=
  A.flatMap fun a => B.map fun b => fun x => a x ∧ b x

theorem sat_conjoin {α : Type} (A B : List (Term α)) (x : α) :
    Sat (conjoin A B) x ↔ Sat A x ∧ Sat B x := by
  constructor
  · rintro ⟨f,h,hx⟩
    unfold conjoin at h
    rw [List.mem_flatMap] at h
    obtain ⟨a,ha,hm⟩ := h
    rw [List.mem_map] at hm
    obtain ⟨b,hb,rfl⟩ := hm
    exact ⟨⟨a,ha,hx.1⟩,⟨b,hb,hx.2⟩⟩
  · rintro ⟨⟨a,ha,hx⟩,⟨b,hb,hy⟩⟩
    refine ⟨(fun z => a z ∧ b z),?_,hx,hy⟩
    unfold conjoin
    rw [List.mem_flatMap]
    refine ⟨a,ha,?_⟩
    rw [List.mem_map]
    exact ⟨b,hb,rfl⟩

def conjunction {α : Type} : List (List (Term α)) → List (Term α)
  | [] => [fun _ => True]
  | a::as => conjoin a (conjunction as)

theorem sat_all {α : Type} (L : List (List (Term α))) (x : α) :
    Sat (conjunction L) x ↔ ∀ A ∈ L, Sat A x := by
  induction L with
  | nil => simp [conjunction,Sat]
  | cons a as ih =>
    simp only [conjunction,sat_conjoin,ih,List.mem_cons]
    constructor
    · rintro ⟨h,hh⟩ X hX
      cases hX with
      | inl hx => exact hx ▸ h
      | inr hx => exact hh X hx
    · intro H
      exact ⟨H a (Or.inl rfl), fun X hx => H X (Or.inr hx)⟩

theorem enumerated_upper_strict : 2774016 < 3145728 := by decide
theorem labelled_placements : 1001 * 3 * 9 = 27027 := by decide
theorem three_hue_two_step :
    ∀ a b : Fin 3, ∃ c : Fin 3, a ≠ c ∧ c ≠ b := by decide

#print axioms sat_conjoin
#print axioms sat_all
#print axioms enumerated_upper_strict
#print axioms labelled_placements
#print axioms three_hue_two_step
end Adaptive

-- For 13 tagged leaves the suppressed cubic skeleton has 11
-- internal vertices; its internal-vertex tree has c leaves,
-- s branch points with s + 2 = c, and d degree-two vertices.
theorem two_sister_core_count (s d : Nat)
   (hs : s + 2 = 2) (hn : 2 + s + d = 11) : s=0 ∧ d=9 := by omega
theorem three_sister_core_count (s d : Nat)
   (hs : s + 2 = 3) (hn : 3 + s + d = 11) : s=1 ∧ d=7 := by omega
theorem cap_thresholds : (1622016 < 3145728) ∧ (2887680 < 3145728) := by decide
#print axioms two_sister_core_count
#print axioms three_sister_core_count
#print axioms cap_thresholds

theorem projection_enlarges_event {ι α : Type} (assignment : ι → α)
    (p : List (ι × α)) (keep : ι → Bool)
    (hp : ∀ x ∈ p, assignment x.1 = x.2) :
    ∀ x ∈ p.filter (fun x => keep x.1), assignment x.1 = x.2 := by
  intro x hx
  exact hp x (List.mem_filter.mp hx).1

example : 2 * (22 + 200 + 63 * 221) + 2 = 28292 := by decide
example : 1769472 * 16 = 3145728 * 9 := by decide

/-- One step of a three-hue symmetric conditioning recurrence. -/
def paletteStep (q : Nat × Nat × Nat) : Nat × Nat × Nat :=
  (q.2.1 + q.2.2, q.1 + q.2.2, q.1 + q.2.1)

theorem paletteStep_bound (q : Nat × Nat × Nat) (w : Nat)
    (hx : q.1 ≤ w) (hy : q.2.1 ≤ w) (hz : q.2.2 ≤ w) :
    (paletteStep q).1 ≤ 2*w ∧ (paletteStep q).2.1 ≤ 2*w ∧
      (paletteStep q).2.2 ≤ 2*w := by
  simp only [paletteStep]
  omega

example : paletteStep (1,0,0) = (0,1,1) := by decide

example : 2 * (20 + 200 + 63 * 219) + 2 = 28036 := by decide
example : 2162688 * 16 = 3145728 * 11 := by decide
example : 432 + 1368 + 6264 + 216 = 8280 := by decide

def membership (m : Fin 16) (i : Fin 4) : Bool := m.val.testBit i.val

theorem at_least_three_plus_two_is_full : ∀ U V : Fin 16,
    ((List.finRange 4).filter (membership U)).length ≥ 3 →
    ((List.finRange 4).filter (membership V)).length ≥ 2 →
    ∀ c : Fin 4, ∃ u v : Fin 4, membership U u = true ∧
      membership V v = true ∧ u.val ^^^ v.val = c.val := by decide

theorem two_distinct_nonzero_span : ∀ u v t : Fin 4,
    u ≠ 0 → v ≠ 0 → u ≠ v →
    t.val ∈ [0,u.val,v.val,u.val ^^^ v.val] := by decide
