import MathProofs.SchreierDipole.Branches
import MathProofs.SchreierDipole.Fixed

/-! Opposite faces of a four-site marking. Rails have two edges,
and rungs have one. All intermediate vertices are included in the
ordinary unweighted path check. -/
namespace SchreierDipole.Rail
open Affine
universe u

def Two (F : Type u) [AddCommGroup F] := ∀ a : F, a+a = 0 → a = 0

def charge : Row := ⟨[2],[0,3]⟩

def Reject (ctx : List Row) : Prop :=
  ∀ b : Bad.{u} .rail, Two b.F → Two b.Q → Holds ctx b.v.f → charge.val b.v.f = 0

def All (ctx tests : List Row) : Prop := ∀ t ∈ tests, Reject.{u} (t::ctx)

variable {ctx tests target : List Row} {e t : Row}

theorem All.nil : All.{u} ctx [] := by simp [All]
theorem All.cons (h : Reject.{u} (t::ctx)) (hs : All.{u} ctx tests) :
    All.{u} ctx (t::tests) := List.forall_mem_cons.mpr ⟨h,hs⟩

def scale (k : ℕ) (r : Row) : Row :=
  if k == 0 then r else ⟨r.p++r.p,r.n++r.n⟩

theorem unscale {F : Type u} [AddCommGroup F] (odd : Two F) {f : ℕ → F} {k : ℕ}
    {r : Row} (h : (scale k r).val f = 0) : r.val f = 0 := by
  unfold scale at h
  split at h
  · exact h
  · apply odd
    simp only [Row.val,List.map_append,List.sum_append] at h ⊢
    exact (show _ = _ from sub_add_sub_comm _ _ _ _).trans h

theorem branch (w : Step.{u} .rail e tests) (j k : ℕ) (p : Proof)
    (h : follows ctx (scale k e) j p) (hs : All.{u} ctx tests) : Reject.{u} ctx := by
  intro b odd two held
  by_contra bad
  apply w b (unscale odd (follows_sound b.v held h))
  exact fun t ht he => bad (hs t ht b odd two (List.forall_mem_cons.mpr ⟨he,held⟩))

theorem equals (j k : ℕ) (p : Proof) (h : follows ctx (scale k charge) j p) : Reject.{u} ctx :=
  fun b odd _ held => unscale odd (follows_sound b.v held h)

def done (ctx : List Row) (i k : ℕ) (p : Proof) : Bool :=
  let targets := Shape.rail.targets
  decide (i < targets.length) && projects ctx (scale k (targets[i]?.getD Row.zero)).flat p

theorem fixed (i k : ℕ) (p : Proof) (h : done ctx i k p) : Reject.{u} ctx := by
  intro b _ two held
  simp only [done,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨hi,h⟩ := h
  rw [List.getElem?_eq_getElem hi, Option.getD_some] at h
  have hv := projects_sound b.v b.π b.inv held (Row.validFlat _ b.v b.π b.inv) h
  exfalso
  apply b.avoid _ (List.getElem_mem hi)
  unfold scale at hv
  split at hv
  · exact hv
  · apply two
    simp only [Row.val,List.map_append,List.sum_append,map_sub,map_add] at hv ⊢
    exact (sub_add_sub_comm _ _ _ _).trans hv

def covers (ctx : List Row) : List Row → List (ℕ × ℕ × Proof) → Bool
  | [], _ => true
  | _::_, [] => false
  | r::l, (j,k,p)::t => follows ctx (scale k r) j p && covers ctx l t

theorem reuse (a : Reject.{u} target) (ps : List (ℕ × ℕ × Proof))
    (h : covers ctx target ps) : Reject.{u} ctx := by
  intro b odd two held
  apply a b odd two
  clear a
  induction target generalizing ps with
  | nil => simp [Holds]
  | cons r l ih =>
    match ps with
    | [] => simp [covers] at h
    | (j,k,p)::t =>
      simp only [covers,Bool.and_eq_true] at h
      exact List.forall_mem_cons.mpr ⟨unscale odd (follows_sound b.v held h.1),ih t h.2⟩

end SchreierDipole.Rail
