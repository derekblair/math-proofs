import URMSigns

/- Two chains of distinct rank classes. A true mark means that some pin
sees that class. A hidden class can tie a visible one on the other side.
The list of projected paths keeps one position per full weak merge. -/
namespace URMSignedRank.Fiber

inductive Move where
  | left
  | right
  | tie
  deriving DecidableEq

abbrev Test := List Move → ℤ
abbrev Path := List (Option Move)

def single (x : Move) (a : Bool) : Option Move := if a then some x else none

def both : Bool → Bool → Option Move
  | true, true => some .tie
  | true, false => some .left
  | false, true => some .right
  | false, false => none

/-- Each recursive call consumes the next class on the left, right or
both. Record an invisible merged class by none, without erasing it yet. -/
def paths : List Bool → List Bool → List Path
  | [], [] => [[]]
  | a::l, [] => (paths l []).map (List.cons (single .left a))
  | [], b::r => (paths [] r).map (List.cons (single .right b))
  | a::l, b::r =>
    (paths l (b::r)).map (List.cons (single .left a)) ++
    (paths (a::l) r).map (List.cons (single .right b)) ++
    (paths l r).map (List.cons (both a b))
termination_by l r => l.length + r.length
decreasing_by all_goals simp <;> omega

def picture : Path → List Move
  | [] => []
  | none::p => picture p
  | some x::p => x :: picture p

def hidden : Path → ℕ
  | [] => 0
  | none::p => hidden p + 1
  | some _::p => hidden p

def weigh (ps : List Path) (f : Test) :=
  (ps.map fun p => (-1 : ℤ)^(hidden p) * f (picture p)).sum

def mass (l r : List Bool) := weigh (paths l r)

def advance (m : Option Move) (g : Test → ℤ) (f : Test) : ℤ :=
  match m with
  | none => -g f
  | some x => g (fun rest => f (x::rest))

theorem weigh_push (m : Option Move) (ps : List Path) (f : Test) :
    weigh (ps.map (List.cons m)) f = advance m (weigh ps) f := by
  induction ps with
  | nil => cases m <;> simp [weigh,advance]
  | cons p ps ih =>
    have head (q : Path) (qs : List Path) (k : Test) :
        weigh (q::qs) k = (-1 : ℤ)^(hidden q) * k (picture q) + weigh qs k := by
      simp [weigh]
    rw [List.map_cons,head,ih]
    cases m <;> simp only [advance,head,hidden,picture,pow_succ] <;> ring

theorem weigh_append (ps qs : List Path) (f : Test) :
    weigh (ps ++ qs) f = weigh ps f + weigh qs f := by
  simp [weigh]

theorem left_mass (a : Bool) (l : List Bool) (f : Test) :
    mass (a::l) [] f = advance (single .left a) (mass l []) f := by
  unfold mass
  rw [paths,weigh_push]

theorem right_mass (b : Bool) (r : List Bool) (f : Test) :
    mass [] (b::r) f = advance (single .right b) (mass [] r) f := by
  unfold mass
  rw [paths,weigh_push]

theorem split_mass (a b : Bool) (l r : List Bool) (f : Test) :
    mass (a::l) (b::r) f =
      advance (single .left a) (mass l (b::r)) f +
      advance (single .right b) (mass (a::l) r) f +
      advance (both a b) (mass l r) f := by
  unfold mass
  rw [paths,weigh_append,weigh_append,weigh_push,weigh_push,weigh_push]

def pins : List Bool → List Bool
  | [] => []
  | false::l => pins l
  | true::l => true :: pins l

def free : List Bool → ℕ
  | [] => 0
  | false::l => free l + 1
  | true::l => free l

/-- Push forward the signed sum to *every* function of the visible
merge. This includes tests imposing coincidences of shared bag ranks.
The two masks can have arbitrarily many alternating free and pinned
classes. -/
theorem collapse (l r : List Bool) (f : Test) :
    mass l r f = (-1 : ℤ)^(free l) * (-1 : ℤ)^(free r) * mass (pins l) (pins r) f := by
  induction l generalizing r f with
  | nil =>
    induction r generalizing f with
    | nil => simp [free,pins]
    | cons b r ih =>
      cases b <;> simp only [free,pins,right_mass,single,Bool.false_eq_true,if_false,
        if_true,advance,ih,pow_zero,pow_succ] <;> ring
  | cons a l left =>
    induction r generalizing f with
    | nil =>
      cases a <;> simp only [free,pins,left_mass,single,Bool.false_eq_true,if_false,
        if_true,advance,left,pow_zero,pow_succ] <;> ring
    | cons b r right =>
      have x := left (b::r)
      have y := left r
      cases a <;> cases b <;>
        simp only [split_mass,single,both,Bool.false_eq_true,if_false,if_true,
          advance,x,right,y,free,pins,pow_succ] <;> ring

end URMSignedRank.Fiber
#print axioms URMSignedRank.Fiber.weigh_push
#print axioms URMSignedRank.Fiber.weigh_append
#print axioms URMSignedRank.Fiber.left_mass
#print axioms URMSignedRank.Fiber.right_mass
#print axioms URMSignedRank.Fiber.split_mass
#print axioms URMSignedRank.Fiber.collapse
