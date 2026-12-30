import MathProofs.HasseJump.AnnotationExpandSpec

/-! # Comparing decoded sets by mutual inclusion

The comparison also works on the unsorted lists produced by a transition.
Reducing colours modulo the palette size makes the specification total
on arbitrary natural codes at every positive size.
-/

namespace HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire
open HasseTreedepth Param

abbrev Test (A : Type) := ℕ → A → A → Bool

variable {A B I J : Type}

def together (p : Test A) (q : Test B) : Test (A × B) :=
  fun k x y => p k x.1 y.1 && q k x.2 y.2

def contained (p : Test A) : Test (List A) :=
  fun k xs ys => xs.all fun x => ys.any (p k x)

def equalSet (p : Test A) : Test (List A) :=
  fun k xs ys => contained p k xs ys && contained p k ys xs

def equalRaw (p : Test A) : Test (BaseData A) :=
  let pairs := equalSet (together p p)
  together (equalSet p) (together pairs (together pairs pairs))

def sameColour : Test ℕ := fun k i j => decide (i % k = j % k)
def sameBit : Test Bool := fun _ i j => decide (i = j)
def sameMask : Test Mask := equalSet (together sameColour sameColour)

def sameEntry : Test (Entry ℕ) :=
  let u := together sameColour (together sameBit sameBit)
  let v := together u sameBit
  let w := together v sameBit
  let x := together w sameBit
  let y := together x sameBit
  let d := together (equalRaw x) (equalSet (equalRaw y))
  let c := together (equalRaw w) (equalSet d)
  let a := together (equalRaw v) (equalSet c)
  together (together (equalRaw u) (equalSet a)) sameBit

def Tests (k : ℕ) (p : Test A) (e : A → I) :=
  ∀ x y, p k x y = true ↔ e x = e y

variable {p : Test A} {q : Test B} {e : A → I} {f : B → J} {k : ℕ}

theorem Tests.pair (h : Tests k p e) (g : Tests k q f) :
    Tests k (together p q) (Prod.map e f) := by
  intro x y
  unfold Tests at h g
  rw [together,Bool.and_eq_true,h,g]
  simp only [Prod.map,Prod.mk.injEq]

theorem contained_iff [DecidableEq I] (h : Tests k p e) (xs ys : List A) :
    contained p k xs ys = true ↔ setRead e xs ⊆ setRead e ys := by
  unfold Tests at h
  simp only [contained,List.all_eq_true,List.any_eq_true,h]
  constructor
  · intro H i hi
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
    obtain ⟨y,hy,t⟩ := H x hx
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨y,hy,t.symm⟩)
  · intro H x hx
    have m : e x ∈ setRead e xs := List.mem_toFinset.mpr (List.mem_map.mpr ⟨x,hx,rfl⟩)
    obtain ⟨y,hy,t⟩ := List.mem_map.mp (List.mem_toFinset.mp (H m))
    exact ⟨y,hy,t.symm⟩

theorem Tests.sets [DecidableEq I] (h : Tests k p e) :
    Tests k (equalSet p) (setRead e) := by
  intro x y
  rw [equalSet,Bool.and_eq_true,contained_iff h,contained_iff h]
  exact ⟨fun t => Finset.Subset.antisymm t.1 t.2,fun t => ⟨t.le,t.ge⟩⟩

theorem Tests.raw [DecidableEq I] (h : Tests k p e) :
    Tests k (equalRaw p) (baseRead e) := by
  have t := (h.pair h).sets
  intro x y
  refine ((h.sets.pair (t.pair (t.pair t))) x y).trans ?_
  simp only [baseRead,Raw.mk.injEq,Prod.map,Prod.mk.injEq,setRead]
  rfl

theorem tests_bit : Tests k sameBit id := fun _ _ => decide_eq_true_iff

variable [NeZero k]

theorem tests_colour : Tests k sameColour (colour k) := by
  intro i j
  simp only [sameColour,decide_eq_true_eq,Fin.ext_iff,colour]

theorem tests_entry : Tests k sameEntry (entryRead (colour k)) := by
  letI := ground.lift.eq (((Ports (Fin k) × Bool) × Bool) × Bool)
  letI := ground.lift.lift.eq ((Ports (Fin k) × Bool) × Bool)
  letI := ground.lift.lift.lift.eq (Ports (Fin k) × Bool)
  have u := (tests_colour (k := k)).pair (tests_bit.pair tests_bit)
  have v := u.pair tests_bit
  have w := v.pair tests_bit
  have x := w.pair tests_bit
  have d := x.raw.pair (x.pair tests_bit).raw.sets
  have c := w.raw.pair d.sets
  have a := v.raw.pair c.sets
  exact (u.raw.pair a.sets).pair tests_bit

theorem tests_mask : Tests k sameMask (maskRead k) := by
  intro x y
  refine (((tests_colour (k := k)).pair tests_colour).sets x y).trans ?_
  change setRead (Raw.relabel (colour k)) x = setRead (Raw.relabel (colour k)) y ↔ _
  constructor
  · intro h
    funext i j
    simp only [maskRead,h]
  · intro h
    ext ⟨i,j⟩
    have eq := congrFun (congrFun h i) j
    exact decide_eq_true_iff.symm.trans ((iff_of_eq (congrArg (· = true) eq)).trans
      decide_eq_true_iff)

end HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire
