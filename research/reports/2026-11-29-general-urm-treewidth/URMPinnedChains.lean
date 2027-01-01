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

/-- A direction consumes the head of each indicated list. The fallback
for a missing head is never used on the projections of a chain. -/
def readChain : List Move → List A → List B → Chain A B
  | [], _, _ => []
  | .left :: ds, a :: l, r => .left a :: readChain ds l r
  | .right :: ds, l, b :: r => .right b :: readChain ds l r
  | .tie :: ds, a :: l, b :: r => .tie a b :: readChain ds l r
  | _, _, _ => []

theorem readChain_spec (w : Chain A B) :
    readChain (w.map direction) (restrictL w) (restrictR w) = w := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    cases x <;> simp only [List.map_cons,direction,restrictL,restrictR,readChain,ih]

theorem chain_ext {w v : Chain A B} (hl : restrictL w = restrictL v)
    (hr : restrictR w = restrictR v) (hs : w.map direction = v.map direction) : w = v := by
  calc
    w = readChain (w.map direction) (restrictL w) (restrictR w) := (readChain_spec w).symm
    _ = readChain (v.map direction) (restrictL v) (restrictR v) := by rw [hs,hl,hr]
    _ = v := readChain_spec v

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
  have test : visible p q w = u ↔ picture (w.map (mark (sees p) (sees q))) = u.map direction := by
    rw [← s]
    constructor
    · intro e
      rw [e]
    · exact chain_ext (w := visible p q w) (v := u) (l.trans hl) (r.trans hr)
  simp only [payment,contribution,test]

theorem chain_mass (p : A → Option ℕ) (q : B → Option ℕ) (l : List A) (r : List B)
    (u : Chain ℕ ℕ) (z : ℤ) (hl : l.filterMap p = restrictL u) (hr : r.filterMap q = restrictR u) :
    ((weave l r).map (payment p q u z)).sum =
      (-1 : ℤ)^(free (l.map (sees p))) * (-1 : ℤ)^(free (r.map (sees q))) * z := by
  have leftPins : pins (l.map (sees p)) = lefts (u.map direction) := by
    rw [pin_list,hl,(directions u).1]
  have rightPins : pins (r.map (sees q)) = rights (u.map direction) := by
    rw [pin_list,hr,(directions u).2]
  refine Eq.trans ?_ (weave_mass (sees p) (sees q) l r (u.map direction) z leftPins rightPins)
  apply congrArg List.sum
  apply List.map_congr_left
  intro w hw
  obtain ⟨left,right⟩ := (weave_spec w l r).mp hw
  exact payment_eq p q u z w (by rw [left,hl]) (by rw [right,hr])

end URMSignedRank.Fiber
#print axioms URMSignedRank.Fiber.readChain_spec
#print axioms URMSignedRank.Fiber.chain_ext
#print axioms URMSignedRank.Fiber.visible_spec
#print axioms URMSignedRank.Fiber.pin_list
#print axioms URMSignedRank.Fiber.directions
#print axioms URMSignedRank.Fiber.payment_eq
#print axioms URMSignedRank.Fiber.chain_mass
