import URMClassMerge

/- On a child chain a tag is the numeric code value of a pinned
class, or none for a free class. The two values on a visible tie
are retained separately until the test against the branch code. -/
namespace URMSignedRank.Fiber
variable {A B : Type}

def direction : Level A B → Move
  | .left _ => .left
  | .right _ => .right
  | .tie _ _ => .tie

theorem chain_ext {w v : Chain A B} (hl : restrictL w = restrictL v)
    (hr : restrictR w = restrictR v) (hs : w.map direction = v.map direction) : w = v := by
  induction w generalizing v with
  | nil => cases v <;> simp_all
  | cons x w ih =>
    cases v with
    | nil => simp at hs
    | cons y v =>
      obtain ⟨same,tail⟩ := List.cons.inj hs
      cases x <;> cases y <;> simp only [direction] at same <;> try contradiction
      · obtain ⟨rfl,h⟩ := List.cons.inj hl
        rw [ih h hr tail]
      · obtain ⟨rfl,h⟩ := List.cons.inj hr
        rw [ih hl h tail]
      · obtain ⟨rfl,h⟩ := List.cons.inj hl
        obtain ⟨rfl,k⟩ := List.cons.inj hr
        rw [ih h k tail]

def pairTag : Option ℕ → Option ℕ → Option (Level ℕ ℕ)
  | none, none => none
  | some i, none => some (.left i)
  | none, some j => some (.right j)
  | some i, some j => some (.tie i j)

def tag (p : A → Option ℕ) (q : B → Option ℕ) : Level A B → Option (Level ℕ ℕ)
  | .left a => pairTag (p a) none
  | .right b => pairTag none (q b)
  | .tie a b => pairTag (p a) (q b)

def visible (p : A → Option ℕ) (q : B → Option ℕ) (w : Chain A B) :=
  w.filterMap (tag p q)

def sees (p : A → Option ℕ) (a : A) := (p a).isSome

theorem visible_spec (p : A → Option ℕ) (q : B → Option ℕ) (w : Chain A B) :
    restrictL (visible p q w) = (restrictL w).filterMap p ∧
    restrictR (visible p q w) = (restrictR w).filterMap q ∧
    (visible p q w).map direction = picture (w.map (mark (sees p) (sees q))) := by
  induction w with
  | nil => simp [visible,restrictL,restrictR,picture]
  | cons x w ih =>
    unfold visible at ih ⊢
    cases x with
    | left a =>
      cases ha : p a <;>
        simp [tag,pairTag,ha,restrictL,restrictR,mark,sees,single,direction,picture,ih]
    | right b =>
      cases hb : q b <;>
        simp [tag,pairTag,hb,restrictL,restrictR,mark,sees,single,direction,picture,ih]
    | tie a b =>
      cases ha : p a <;> cases hb : q b <;>
        simp [tag,pairTag,ha,hb,restrictL,restrictR,mark,sees,both,direction,picture,ih]

theorem pin_list (p : A → Option ℕ) (l : List A) :
    pins (l.map (sees p)) = (l.filterMap p).map (fun _ => true) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases ha : p a <;> simp [sees,ha,pins,ih]

theorem directions (u : Chain A B) :
    lefts (u.map direction) = (restrictL u).map (fun _ => true) ∧
    rights (u.map direction) = (restrictR u).map (fun _ => true) := by
  induction u with
  | nil => exact ⟨rfl,rfl⟩
  | cons x w ih =>
    cases x <;> simp [direction,lefts,rights,restrictL,restrictR,ih]

/-- Here the indicator compares the actual two numeric values on every
visible tie. In particular a tie of unequal expected pins fails. -/
def payment (p : A → Option ℕ) (q : B → Option ℕ) (u : Chain ℕ ℕ) (z : ℤ)
    (w : Chain A B) : ℤ :=
  if visible p q w = u then (-1 : ℤ)^(hidden (w.map (mark (sees p) (sees q)))) * z else 0

theorem payment_eq (p : A → Option ℕ) (q : B → Option ℕ) (u : Chain ℕ ℕ)
    (z : ℤ) (w : Chain A B) (hl : (restrictL w).filterMap p = restrictL u)
    (hr : (restrictR w).filterMap q = restrictR u) :
    payment p q u z w = contribution (sees p) (sees q) (u.map direction) z w := by
  obtain ⟨l,r,s⟩ := visible_spec p q w
  have test : visible p q w = u ↔ picture (w.map (mark (sees p) (sees q))) = u.map direction :=
    ⟨fun e => s.symm.trans (congrArg (List.map direction) e),
      fun e => chain_ext (l.trans hl) (r.trans hr) (s.trans e)⟩
  by_cases h : visible p q w = u
  · simp only [payment,contribution,if_pos h,if_pos (test.mp h)]
  · simp only [payment,contribution,if_neg h,if_neg (mt test.mpr h)]

theorem chain_mass (p : A → Option ℕ) (q : B → Option ℕ) (l : List A) (r : List B)
    (u : Chain ℕ ℕ) (z : ℤ) (hl : l.filterMap p = restrictL u) (hr : r.filterMap q = restrictR u) :
    ((weave l r).map (payment p q u z)).sum =
      (-1 : ℤ)^(free (l.map (sees p))) * (-1 : ℤ)^(free (r.map (sees q))) * z := by
  have eq : (weave l r).map (payment p q u z) =
      (weave l r).map (contribution (sees p) (sees q) (u.map direction) z) := by
    apply List.map_congr_left
    intro w hw
    obtain ⟨left,right⟩ := (weave_spec w l r).mp hw
    exact payment_eq p q u z w (by rw [left,hl]) (by rw [right,hr])
  rw [eq]
  exact weave_mass _ _ _ _ _ _ (by rw [pin_list,hl,(directions u).1])
    (by rw [pin_list,hr,(directions u).2])

end URMSignedRank.Fiber
#print axioms URMSignedRank.Fiber.chain_ext
#print axioms URMSignedRank.Fiber.visible_spec
#print axioms URMSignedRank.Fiber.pin_list
#print axioms URMSignedRank.Fiber.directions
#print axioms URMSignedRank.Fiber.payment_eq
#print axioms URMSignedRank.Fiber.chain_mass
