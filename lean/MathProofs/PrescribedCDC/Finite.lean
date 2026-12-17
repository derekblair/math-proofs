import MathProofs.PrescribedCDC.FiveTerminalBridge
import Mathlib.Data.Fintype.Pi

/-!
# A finite certificate for all five-mark trees

The entries are mathematical profiles, with one upper bound for each
ordered cut. All operations below use finite types and exact arithmetic.
No statement about an unbounded family of trees is a certificate field.
-/

namespace MarkedTreeCut.FivePalette
open Finset

abbrev Marks := Fin 5
abbrev Mask := Marks → Bool
abbrev Bound := Mask → ℕ

structure Row where
  points : Finset Point
  cap : Bound

def opp (s : Mask) : Mask := fun i => !(s i)

def joinCap (a b : Bound) (s : Mask) : ℕ :=
  min 4 (min (a s + b s) (1 + (a (opp s) + b (opp s))))

def joinPoints (X Y : Finset Point) : Finset Point :=
  ((X ×ˢ Y).image forkOne) ∪ ((X ×ˢ Y).image forkTwo)

def Row.join (a b : Row) : Row := ⟨joinPoints a.points b.points, joinCap a.cap b.cap⟩

def Row.leaf (i : Marks) : Row :=
  ⟨{projection (pointFlux i sA)},fun s => if s i then 1 else 0⟩

def Row.Rich (a : Row) : Prop :=
  (∃ v : Nibble, ∀ u : Nibble, coords u v ∈ a.points) ∨
  (∃ u : Nibble, ∀ v : Nibble, coords u v ∈ a.points)

def Row.Below (a b : Row) : Prop :=
  a.points = b.points ∧ ∀ s, a.cap s ≤ b.cap s

def Row.CanGlue (a b : Row) : Prop :=
  ∀ s : Mask, (∃ i j, s i ≠ s j) → 4 ≤ a.cap s + b.cap s

def Row.Gap (a b : Row) : Prop :=
  ¬a.Rich ∧ b.Rich ∧ a.points.card ≤ 8 ∧ 248 ≤ b.points.card

def Row.Pass (a b : Row) : Prop :=
  a.CanGlue b → (∃ p ∈ a.points, p ∈ b.points) ∨ a.Gap b ∨ b.Gap a

def Covered (D : List Row) (a : Row) : Prop :=
  ∃ b ∈ D, a.Below b

def Row.Step (D : List Row) (a b : Row) : Prop :=
  ¬a.Rich → ¬b.Rich →
    (a.join b).points = univ ∨ Covered D (a.join b)

def Valid (D : List Row) : Prop :=
  (∀ i : Marks, Covered D (.leaf i)) ∧
  (∀ a ∈ D, ∀ b ∈ D, Row.Step D a b ∧ Row.Pass a b)

instance (a : Row) : Decidable a.Rich := by unfold Row.Rich; infer_instance
instance (a b : Row) : Decidable (a.Below b) := by unfold Row.Below; infer_instance
instance (a b : Row) : Decidable (a.CanGlue b) := by unfold Row.CanGlue; infer_instance
instance (a b : Row) : Decidable (a.Gap b) := by unfold Row.Gap; infer_instance
instance (a b : Row) : Decidable (a.Pass b) := by unfold Row.Pass; infer_instance
instance (D : List Row) (a : Row) : Decidable (Covered D a) := by unfold Covered; infer_instance
instance (D : List Row) (a b : Row) : Decidable (Row.Step D a b) := by unfold Row.Step; infer_instance
instance (D : List Row) : Decidable (Valid D) := by unfold Valid; infer_instance

def check (D : List Row) : Bool := decide (Valid D)

noncomputable def summarize (x : Branch Marks) : Row :=
  ⟨profileFin x, fun s => (envelope 4 s x).1⟩

theorem cap_opp (x : Branch Marks) (s : Mask) :
    (summarize x).cap (opp s) = (envelope 4 s x).2 := by
  exact congrArg (min 4) (complement_optimum s x false)

theorem summary_leaf (i : Marks) : summarize (.leaf i) = .leaf i := by
  have f : profileFin (.leaf i) = {projection (pointFlux i sA)} := by
    ext p
    rw [mem_profileFin,projected_leaf]
    simp
  have c : (fun s : Mask => (envelope 4 s (.leaf i)).1) =
      (fun s => if s i then 1 else 0) := by
    funext s
    cases h : s i <;> simp [envelope,optimum,mismatch,h]
  unfold summarize Row.leaf
  rw [f,c]

theorem summary_fork (x y : Branch Marks) :
    summarize (.fork x y) = (summarize x).join (summarize y) := by
  have c : (fun s : Mask => (envelope 4 s (.fork x y)).1) =
      joinCap (summarize x).cap (summarize y).cap := by
    funext s
    rw [joinCap,cap_opp,cap_opp,envelope_fork]
    rfl
  unfold summarize
  rw [profileFin_fork,c]
  rfl

theorem summary_rich (x : Branch Marks) (a : Row) (h : (summarize x).Below a) :
    a.Rich ↔ rich x := by
  unfold Row.Rich
  rw [← h.1]
  simp only [summarize, mem_profileFin, rich, hRich, vRich]

theorem summary_gap {x y : Branch Marks} {a b : Row}
    (ha : (summarize x).Below a) (hb : (summarize y).Below b) (g : a.Gap b) :
    ¬rich x ∧ rich y ∧ profileSize x ≤ 8 ∧ 248 ≤ profileSize y := by
  have ea : profileFin x = a.points := ha.1
  have eb : profileFin y = b.points := hb.1
  unfold profileSize
  rw [ea,eb]
  exact ⟨mt (summary_rich x a ha).mpr g.1,(summary_rich y b hb).mp g.2.1,g.2.2⟩

theorem Row.Below.join {a b c d : Row} (h : a.Below c) (k : b.Below d) :
    (a.join b).Below (c.join d) := by
  refine ⟨by simp only [Row.join,h.1,k.1],?_⟩
  intro s
  exact min_le_min le_rfl (min_le_min (Nat.add_le_add (h.2 s) (k.2 s))
    (Nat.add_le_add_left (Nat.add_le_add (h.2 (opp s)) (k.2 (opp s))) _))

theorem robust_iff_glue (x y : Branch Marks) :
    Robust x y ↔ (summarize x).CanGlue (summarize y) := by
  constructor
  · intro h s hs
    exact ((envelope_glue 4 s x y).mp (h s hs)).1
  · intro h s hs
    obtain ⟨i,j,hij⟩ := hs
    apply (envelope_glue 4 s x y).mpr
    have u := h (opp s) ⟨i,j,by simpa [opp] using hij⟩
    rw [cap_opp,cap_opp] at u
    exact ⟨h s ⟨i,j,hij⟩,u⟩

theorem full_meets (x y : Branch Marks) (h : (summarize x).points = univ) :
    ZeroJoin x y Color := by
  obtain ⟨p,hp⟩ := profile_exists y
  refine ⟨sA,(zero_join_iff_profile_intersection x y).mpr ⟨p,?_,hp⟩⟩
  apply (mem_profileFin x p).mp
  change p ∈ (summarize x).points
  rw [h]
  exact mem_univ _

theorem Valid.covers_fork {D : List Row} (ok : Valid D) (x y z : Branch Marks)
    (o : Obstruction (.fork x y) z Color) (hx : ¬rich x) (hy : ¬rich y)
    (ax : Covered D (summarize x)) (ay : Covered D (summarize y)) :
    Covered D (summarize (.fork x y)) := by
  obtain ⟨a,ha,hxa⟩ := ax
  obtain ⟨b,hb,hyb⟩ := ay
  have h := hxa.join hyb
  rw [summary_fork]
  rcases (ok.2 a ha b hb).1 (mt (summary_rich x a hxa).mp hx)
    (mt (summary_rich y b hyb).mp hy) with full | ⟨c,hc,h'⟩
  · exact (o.2 (full_meets _ z (by rw [summary_fork,h.1,full]))).elim
  · exact ⟨c,hc,h.1.trans h'.1,fun s => (h.2 s).trans (h'.2 s)⟩

theorem Valid.solver {D : List Row} (ok : Valid D) (x y : Branch Marks) (h : Robust x y) :
    ZeroJoin x y Color := by
  refine has_flow_of_five_terminal (fun t => Covered D (summarize t))
    (fun i => by rw [summary_leaf]; exact ok.1 i) ok.covers_fork ?_ x y h
  rintro u v o ⟨a,ha,hua⟩ ⟨b,hb,hvb⟩
  have glue := (robust_iff_glue u v).mp o.1
  have can : a.CanGlue b := fun s hs =>
    (glue s hs).trans (Nat.add_le_add (hua.2 s) (hvb.2 s))
  rcases (ok.2 a ha b hb).2 can with ⟨p,hu,hv⟩ | g | g
  · rw [← hua.1] at hu
    rw [← hvb.1] at hv
    exact (o.2 ⟨sA,(zero_join_iff_profile_intersection u v).mpr
      ⟨p,(mem_profileFin u p).mp hu,(mem_profileFin v p).mp hv⟩⟩).elim
  · exact .inl (summary_gap hua hvb g)
  · exact .inr (summary_gap hvb hua g)

/-- No externally supplied cut, profile, transport, or smaller solver premises. -/
theorem check_sound {D : List Row} (h : check D = true) (x y : Branch Marks) (r : Robust x y) :
    ZeroJoin x y Color :=
  Valid.solver (of_decide_eq_true h) x y r

end MarkedTreeCut.FivePalette
