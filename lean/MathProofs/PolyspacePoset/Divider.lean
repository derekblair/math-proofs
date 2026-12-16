import MathProofs.PolyspacePoset.BitBound

/-! Restoring division. The subtractor consumes the low bits first
and returns the low difference and one borrow bit. The dividend
is consumed from the other end, one column per recursive return. -/
namespace PolyspacePoset.Serial
open Machine

def subtract : ℕ → ℕ → ℕ → ℕ → Job (ℕ × Bool)
  | 0, _, _, c => ⟨(0,decide (c = 1)),unit⟩
  | d+1, x, y, c =>
    let next := subtract d (x/2) (y/2) (if x%2 < y%2 + c then 1 else 0)
    ⟨((x%2 + 2 - (y%2+c))%2 + 2*next.out.1,next.out.2),together (fixed 32) next.cost⟩

theorem subtract_spec {d x y c : ℕ} (hx : x < 2^d) (hy : y < 2^d) (hc : c ≤ 1) :
    let r := subtract d x y c
    r.out.1 < 2^d ∧
    r.out.1 + y + c = x + (if r.out.2 then 2^d else 0) ∧ r.cost.time = 32*d + 1 := by
  induction d generalizing x y c with
  | zero =>
    simp only [pow_zero] at hx hy
    obtain rfl : x = 0 := by omega
    obtain rfl : y = 0 := by omega
    rcases (show c = 0 ∨ c = 1 by omega) with rfl|rfl <;> decide
  | succ d ih =>
    rw [pow_succ'] at hx hy
    let b := if x%2 < y%2+c then 1 else 0
    have h := ih (x := x/2) (y := y/2) (c := b) (by omega) (by omega)
      (by unfold b; split <;> omega)
    simp only [subtract,together,fixed,pow_succ']
    dsimp only [b] at h
    split_ifs at * <;> omega

def divide (d y : ℕ) : ℕ → ℕ → Job (ℕ × ℕ)
  | 0, _ => ⟨(0,0),unit⟩
  | k+1, x =>
    let h := divide d y k (x/2)
    let z := 2*h.out.2 + x%2
    let t := subtract (d+1) z y 0
    let out := if t.out.2 then (2*h.out.1,z) else (2*h.out.1+1,t.out.1)
    ⟨out,together h.cost (together t.cost (fixed 12))⟩

def divisionTime (d k : ℕ) := 1 + k * (32*(d+1)+1+12)

theorem divide_spec {k d x y : ℕ} (hx : x < 2^k) (hy : y < 2^d) (pos : 0 < y) :
    let r := divide d y k x
    r.out = (x/y,x%y) ∧ r.cost.time = divisionTime d k := by
  induction k generalizing x with
  | zero =>
    have e : x = 0 := by rw [pow_zero] at hx; omega
    simp [e,divide,unit,divisionTime]
  | succ k ih =>
    rw [pow_succ'] at hx
    obtain ⟨e,t⟩ := ih (x := x/2) (by omega)
    let h := divide d y k (x/2)
    let z := 2*h.out.2+x%2
    have a := Nat.mod_lt (x/2) pos
    have b := Nat.mod_add_div (x/2) y
    rw [← show h.out.2 = (x/2)%y from congrArg Prod.snd e] at a b
    rw [← show h.out.1 = (x/2)/y from congrArg Prod.fst e] at b
    obtain ⟨u,g,p⟩ := subtract_spec (d := d+1) (x := z) (y := y) (c := 0)
      (by unfold z; rw [pow_succ']; omega) (by rw [pow_succ']; omega) (by decide)
    let r := subtract (d+1) z y 0
    change r.out.1 + y + 0 = z + (if r.out.2 then 2^(d+1) else 0) at g
    change r.out.1 < 2^(d+1) at u
    change (if r.out.2 then (2*h.out.1,z) else (2*h.out.1+1,r.out.1)) = _ ∧
      h.cost.time + (r.cost.time + 12) = _
    constructor
    · split
      next k' =>
        rw [ite_eq_left k'] at g
        have q := (Nat.div_mod_unique pos).mpr (show z+y*(2*h.out.1)=x ∧ z<y by
          unfold z at *; rw [mul_left_comm]; omega)
        exact Prod.ext q.1.symm q.2.symm
      next k' =>
        rw [ite_eq_right k'] at g
        have q := (Nat.div_mod_unique pos).mpr (show r.out.1+y*(2*h.out.1+1)=x ∧ r.out.1<y by
          rw [mul_add,mul_left_comm]; unfold z at g; omega)
        exact Prod.ext q.1.symm q.2.symm
    · change h.cost.time = divisionTime d k at t
      change r.cost.time = 32*(d+1)+1 at p
      rw [t,p,divisionTime,divisionTime]
      ring

end PolyspacePoset.Serial
