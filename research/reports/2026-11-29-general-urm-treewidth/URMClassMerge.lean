import URMVisibleMerge

/- Keep the actual child classes until after restriction. For example
each label can be the set of vertices in a child rank class. Position
in the merged list is the dense numeric rank. -/
namespace URMSignedRank.Fiber
variable {A B : Type}

inductive Level (A B : Type) where
  | left (a : A)
  | right (b : B)
  | tie (a : A) (b : B)
  deriving DecidableEq

abbrev Chain (A B : Type) := List (Level A B)

def restrictL : Chain A B → List A
  | [] => []
  | .left a::w | .tie a _::w => a :: restrictL w
  | .right _::w => restrictL w

def restrictR : Chain A B → List B
  | [] => []
  | .right b::w | .tie _ b::w => b :: restrictR w
  | .left _::w => restrictR w

def weave : List A → List B → List (Chain A B)
  | [], [] => [[]]
  | a::l, [] => (weave l []).map (List.cons (.left a))
  | [], b::r => (weave [] r).map (List.cons (.right b))
  | a::l, b::r =>
    ((weave l (b::r)).map (List.cons (.left a)) ++
      (weave (a::l) r).map (List.cons (.right b))) ++
    (weave l r).map (List.cons (.tie a b))
termination_by l r => l.length + r.length
decreasing_by all_goals simp <;> omega

theorem mem_push {T : Type} (a b : T) (w : List T) (xs : List (List T)) :
    a::w ∈ xs.map (List.cons b) ↔ a = b ∧ w ∈ xs := by
  constructor
  · intro h
    obtain ⟨y,hy,eq⟩ := List.mem_map.mp h
    obtain ⟨rfl,rfl⟩ := List.cons.inj eq
    exact ⟨rfl,hy⟩
  · rintro ⟨rfl,h⟩
    exact List.mem_map.mpr ⟨w,h,rfl⟩

/-- Membership is characterized by restriction alone. Neither label
equality nor distinctness of labels within a child is needed. -/
theorem weave_spec (w : Chain A B) (l : List A) (r : List B) :
    w ∈ weave l r ↔ restrictL w = l ∧ restrictR w = r := by
  induction w generalizing l r with
  | nil => cases l <;> cases r <;> simp [weave,restrictL,restrictR]
  | cons x w ih =>
    cases x <;> cases l <;> cases r <;>
      simp only [weave,restrictL,restrictR,List.mem_append,mem_push,ih] <;>
      simp [and_assoc,and_left_comm,and_comm]

theorem push_distinct {T : Type} (a : T) {xs : List (List T)} (h : xs.Nodup) :
    (xs.map (List.cons a)).Nodup :=
  h.map (by intro x y eq; exact (List.cons.inj eq).2)

theorem pushes_disjoint {T : Type} {a b : T} (ne : a ≠ b) (xs ys : List (List T)) :
    List.Disjoint (xs.map (List.cons a)) (ys.map (List.cons b)) := by
  intro w hw hy
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hw
  obtain ⟨y,_,eq⟩ := List.mem_map.mp hy
  exact ne (List.cons.inj eq.symm).1

theorem weave_distinct (l : List A) (r : List B) : (weave l r).Nodup := by
  induction l generalizing r with
  | nil =>
    induction r with
    | nil => simp [weave]
    | cons b r ih => rw [weave]; exact push_distinct _ ih
  | cons a l left =>
    induction r with
    | nil => rw [weave]; exact push_distinct _ (left [])
    | cons b r right =>
      rw [weave,List.nodup_append',List.nodup_append']
      refine ⟨⟨push_distinct _ (left _),push_distinct _ right,
        pushes_disjoint (by intro e; cases e) _ _⟩,push_distinct _ (left _),?_⟩
      intro w hw ht
      rcases List.mem_append.mp hw with hl|hr
      · obtain ⟨_,_,rfl⟩ := List.mem_map.mp hl
        simp at ht
      · obtain ⟨_,_,rfl⟩ := List.mem_map.mp hr
        simp at ht

def mark (p : A → Bool) (q : B → Bool) : Level A B → Option Move
  | .left a => single .left (p a)
  | .right b => single .right (q b)
  | .tie a b => both (p a) (q b)

theorem mark_weave (p : A → Bool) (q : B → Bool) (l : List A) (r : List B) :
    (weave l r).map (List.map (mark p q)) = paths (l.map p) (r.map q) := by
  have push (x : Level A B) (ws : List (Chain A B)) :
      (ws.map (List.cons x)).map (List.map (mark p q)) =
        (ws.map (List.map (mark p q))).map (List.cons (mark p q x)) := by
    simp only [List.map_map,Function.comp_def,List.map_cons]
  induction l generalizing r with
  | nil =>
    induction r with
    | nil => simp [weave,paths]
    | cons b r ih =>
      rw [weave,push,ih,List.map_cons,List.map_nil,paths,mark]
  | cons a l left =>
    induction r with
    | nil => rw [weave,push,left,List.map_cons,List.map_nil,paths,mark]
    | cons b r right =>
      rw [weave,List.map_append,List.map_append,push,push,push,left,right,left]
      simp only [List.map_cons,paths,mark,List.append_assoc]

/-- Count only chains inducing w. Each full chain is visited once,
even if different chains have identical projected paths. -/
def contribution (p : A → Bool) (q : B → Bool) (w : List Move) (z : ℤ) (u : Chain A B) :=
  if picture (u.map (mark p q)) = w then (-1 : ℤ)^(hidden (u.map (mark p q))) * z else 0

theorem weave_mass (p : A → Bool) (q : B → Bool) (l : List A) (r : List B)
    (w : List Move) (z : ℤ) (hl : pins (l.map p) = lefts w) (hr : pins (r.map q) = rights w) :
    ((weave l r).map (contribution p q w z)).sum =
      (-1 : ℤ)^(free (l.map p)) * (-1 : ℤ)^(free (r.map q)) * z := by
  refine Eq.trans ?_ (fiber_hit (l.map p) (r.map q) w z hl hr)
  unfold mass weigh
  rw [← mark_weave p q l r,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro u _
  change contribution p q w z u =
    (-1 : ℤ)^(hidden (u.map (mark p q))) * hit w z (picture (u.map (mark p q)))
  by_cases h : picture (u.map (mark p q)) = w
  · simp only [contribution,hit,if_pos h]
  · simp only [contribution,hit,if_neg h,mul_zero]

end URMSignedRank.Fiber
#print axioms URMSignedRank.Fiber.mem_push
#print axioms URMSignedRank.Fiber.weave_spec
#print axioms URMSignedRank.Fiber.push_distinct
#print axioms URMSignedRank.Fiber.pushes_disjoint
#print axioms URMSignedRank.Fiber.weave_distinct
#print axioms URMSignedRank.Fiber.mark_weave
#print axioms URMSignedRank.Fiber.weave_mass
