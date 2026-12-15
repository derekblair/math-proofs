import MathProofs.SchreierDipole.Wrap
import MathProofs.SchreierDipole.UseWindow

namespace SchreierDipole.Affine

universe u
open scoped IsMulCommutative
variable {G : Type u} [Group G] [IsMulCommutative (commutator G)]
  (H : Subgroup G) (x y : G)

def loc : Shape → ℕ → Site
  | .band, i => if i < 3 then (i,0) else ((i:ℤ)-3,1)
  | _, i => (i,0)

def period : Shape → Site
  | .rail => 0
  | .slit => (0,1)
  | .line => (0,1)
  | .rise => (-2,1)
  | .band => (0,2)

def Separated (L : AddSubgroup Site) (d : Shape) : Prop :=
  ∀ b i j, d.allowed b i → d.allowed b j → loc d i - loc d j ∈ L → i = j

theorem horizontal (d : Shape) (hd : d ≠ .rail) (i : ℕ) (he : d.east i) :
    loc d (d.horizontal i) = loc d i + (1,0) := by
  cases d <;> simp [Shape.east,Shape.horizontal,loc] at *
  split_ifs <;> simp <;> omega

theorem vertical (d : Shape) (hd : d ≠ .rail) (i : ℕ) (hi : i < d.lamps) (h : H)
    (hh : Abelianization.of (h : G) = marked x y (period d)) :
    ∃ c : Fiber H, ∀ a, move H y (sheet H x y (loc d i) a) =
      sheet H x y (loc d (d.dest i)) ((if d.twist i then linear H h a else a) + c) := by
  by_cases ht : d.twist i
  · simp only [ht,ite_true]
    apply wrap
    rw [hh]
    congr 1
    cases d <;> simp [loc,period,Shape.dest,Shape.twist,Shape.lamps] at *
    all_goals split_ifs <;> simp <;> omega
  have e : loc d (d.dest i) = loc d i + (0,1) := by
    cases d <;> simp [loc,Shape.dest,Shape.twist] at *
    split_ifs <;> simp <;> omega
  simp only [ht,e]
  refine ⟨coord H (correction x y (loc d i)), fun a => ?_⟩
  obtain ⟨a,rfl⟩ := coord_surj H a
  change coset H ((a : G) * rep x y (loc d i) * y) =
    coset H ((a : G) * (rep x y (loc d i) * y * (rep x y (loc d i + (0,1)))⁻¹) *
      rep x y (loc d i + (0,1)))
  congr 1
  group

theorem embedded (d : Shape) (hd : d ≠ .rail ∧ d ≠ .slit) (proof : Reject.{u} d [])
    (hp : period d ∈ periods H x y) (sep : Separated (periods H x y) d)
    (proper : d = .line → Proper H x y) : Dyadic (Edge H x y) := by
  obtain ⟨h,hh⟩ := representative H x y hp
  let T := linear H h
  let s := fun i => sheet H x y (loc d i)
  have choose : ∀ i, ∃ c : Fiber H, ∀ a, i < d.lamps → move H y (s i a) =
      s (d.dest i) ((if d.twist i then T a else a) + c) := by
    intro i
    by_cases hi : i < d.lamps
    · obtain ⟨c,hc⟩ := vertical H x y d hd.1 i hi h hh
      exact ⟨c,fun a _ => hc a⟩
    · exact ⟨0,fun _ h' => (hi h').elim⟩
  let c i := (choose i).choose
  let v := values T c
  have move_y (i : ℕ) (a : Fiber H) (hi : i < d.lamps) :
      move H y (s i a) = s (d.dest i) ((if d.twist i then v.T a else a) + offset v i) := by
    have bound : d.lamps < 8 := by cases d <;> decide
    rw [show offset v i = c i from offset_values T c i (by omega)]
    exact (choose i).choose_spec a hi
  have w : Window (Edge H x y) d v := by
    refine ⟨s,?_,edge_symm H x y,fun _ _ => Or.inl rfl,?_,
      fun i a hi => Or.inr (Or.inr (by
        have h0 : d.dark i = false := by have := hd.1; cases d <;> first | rfl | contradiction
        rw [h0]
        exact move_y i a hi))⟩
    · intro b i j a t hi hj eq
      have clear : ∀ p, p = loc d i - loc d j → marked x y p ∈ stabilizerImage H → p = 0 := by
        rintro _ rfl mem
        rw [sep b i j hi hj mem, sub_self]
      obtain ⟨he,hf⟩ := separation H x y clear rfl eq
      exact ⟨sep b i j hi hj (by rw [he,sub_self];exact AddSubgroup.zero_mem _),hf⟩
    · intro i a he
      right
      left
      obtain ⟨a,rfl⟩ := coord_surj H a
      simp only [s,sheet_coord,move_coset,horizontal d hd.1 i he,mul_assoc,east_rep]
  obtain ⟨hr,hs⟩ := hd
  cases d with
  | slit => contradiction
  | rail => contradiction
  | rise => exact rise w proof
  | band => exact band w proof
  | line =>
    apply line w proof
    intro i hi a e
    apply (proper rfl (s i a)).2.1
    exact (move_y i a hi).symm ▸ congrArg (s i) e.symm

end SchreierDipole.Affine
