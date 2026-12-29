import MathProofs.HasseJump.ExpressionLocalTime
import MathProofs.HasseJump.ExpressionProbeTwo

/-! # A sufficient condition for unrestricted discovery

A bounded tape on K colours pays for a support list up to
2^(K*K) times a fixed power of n+1. Test this by division. On failure
the exhaustive branch receives the empty order.
-/

namespace HasseJump.Clique.Search.LocalSupports
open HasseTreedepth Param Slots.Syntax Frontier.Exact
open Profiles (width target)
open Probe.Table (improved improved_bounds improved_exact)

abbrev Bundle := Poset × Source

def initial (d : Bool) (p : Poset) : Bundle := (p,improved d p)

def allowed (d : Bool) (e : ℕ) (q : Bundle) :=
  decide (1 ≤ District.shrink ((q.1.code.N+1)^e) 2 (residual d q.1 - q.2.1*q.2.1))

def send (d : Bool) (e : ℕ) (q : Bundle) := bif allowed d e q then q.1 else empty

def select (d : Bool) (e : ℕ) (q : Bundle × Source) :=
  bif allowed d e q.1 then q.2 else q.1.2

def adaptive (d : Bool) (e : ℕ) (p : Poset) :=
  let q := initial d p
  select d e (q,assemble d (send d e q))

variable (d : Bool) (e : ℕ) (p : Poset)

theorem allowed_iff (q : Bundle) :
    allowed d e q = true ↔ 2^(residual d q.1 - q.2.1*q.2.1) ≤ (q.1.code.N+1)^e := by
  rw [allowed,decide_eq_true_eq,District.shrink_eq,
    Nat.le_div_iff_mul_le (Nat.pow_pos (by decide : 0 < 2)),one_mul]

theorem hit (ok : allowed d e (initial d p) = true) :
    adaptive d e p = assemble d p := by
  change (bif allowed d e (initial d p) then assemble d (send d e (initial d p))
    else (initial d p).2) = _
  rw [ok,Bool.cond_true,send,ok,Bool.cond_true] <;> rfl

theorem miss (no : allowed d e (initial d p) = false) :
    adaptive d e p = improved d p := by
  change (bif allowed d e (initial d p) then assemble d (send d e (initial d p))
    else (initial d p).2) = _
  rw [no,Bool.cond_false] <;> rfl

theorem adaptive_spec :
    let w := adaptive d e p
    width d p ≤ w.1 ∧ w.1 ≤ (improved d p).1 ∧ PresentsAt d p w w.1 := by
  dsimp only
  cases h : allowed d e (initial d p) with
  | true =>
    rw [hit d e p h]
    have eq : (assemble d p).1 = width d p := palette d p
    rw [eq]
    exact ⟨le_rfl,(improved_bounds d p).1,spec d p⟩
  | false =>
    rw [miss d e p h]
    obtain ⟨t,pres,_,eq,_⟩ :=
      (Probe.Table.build_spec d (Probe.Table.extra d) p).2.2.2
    exact ⟨(improved_bounds d p).1,le_rfl,t,pres,eq⟩

theorem exact_iff :
    (adaptive d e p).1 = width d p ↔
      allowed d e (initial d p) = true ∨ (improved d p).1 = width d p := by
  cases h : allowed d e (initial d p) with
  | true => exact iff_of_true (by rw [hit d e p h]; exact palette d p) (.inl rfl)
  | false =>
    rw [miss d e p h,Bool.false_eq_true,false_or]

theorem exact_of_size (h : 2^(residual d p - width d p * width d p) ≤ (p.code.N+1)^e) :
    (adaptive d e p).1 = width d p := by
  have le := (improved_bounds d p).1
  apply (exact_iff d e p).mpr
  left
  apply (allowed_iff d e _).mpr
  exact (Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.sub_le_sub_left (Nat.mul_le_mul le le) (residual d p))).trans h

theorem exact_of_three (le : (improved d p).1 ≤ 3) :
    (adaptive d e p).1 = width d p := by
  apply (exact_iff d e p).mpr
  right
  by_cases small : width d p ≤ 2
  · exact improved_exact d p (.inl small)
  have := (improved_bounds d p).1
  omega

theorem residual_size : residual d p ≤ p.code.N := by
  apply maxList_le
  intro j hj
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hj
  exact (request_size d _).trans ((Saturated.Local.request_size d _).trans (Parts.size_le p i))

/-- A strict gap makes the square of the successor available. -/
theorem exact_of_gap (h : 2^(residual d p - (width d p + 1)*(width d p + 1)) ≤ (p.code.N+1)^e) :
    (adaptive d e p).1 = width d p := by
  apply (exact_iff d e p).mpr
  by_cases eq : (improved d p).1 = width d p
  · exact .inr eq
  have lo : width d p + 1 ≤ (improved d p).1 := by
    have := (improved_bounds d p).1
    omega
  left
  apply (allowed_iff d e _).mpr
  exact (Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.sub_le_sub_left (Nat.mul_le_mul lo lo) (residual d p))).trans h

theorem exact_of_residual (h : 2^(residual d p - 16) ≤ (p.code.N+1)^e) :
    (adaptive d e p).1 = width d p := by
  by_cases small : width d p ≤ 2
  · exact (exact_iff d e p).mpr (.inr (improved_exact d p (.inl small)))
  have lo : 4 ≤ width d p + 1 := by omega
  apply exact_of_gap
  exact (Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.sub_le_sub_left (Nat.mul_le_mul lo lo) (residual d p))).trans h

theorem exact_sixteen (h : residual d p ≤ 16) : (adaptive d e p).1 = width d p := by
  apply exact_of_residual
  rw [Nat.sub_eq_zero_of_le h,pow_zero]
  exact Nat.pow_pos (Nat.succ_pos _)

theorem exact_twenty (h : residual d p ≤ 20) : (adaptive d 1 p).1 = width d p := by
  by_cases small : residual d p ≤ 16
  · exact exact_sixteen d 1 p small
  have n := residual_size d p
  apply exact_of_residual
  rw [pow_one]
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) (show residual d p - 16 ≤ 4 by omega)).trans
    (show 16 ≤ p.code.N + 1 by omega)

theorem exact_eligible (h : Woods.eligible p = true) :
    (adaptive d e p).1 = width d p :=
  exact_sixteen d e p ((residual_le d p).trans
    ((Saturated.Local.no_requests p d h).le.trans (Nat.zero_le 16)))

end HasseJump.Clique.Search.LocalSupports
