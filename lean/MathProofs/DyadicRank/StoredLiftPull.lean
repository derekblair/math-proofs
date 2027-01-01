import MathProofs.DyadicRank.StoredLiftQuery
import MathProofs.DyadicRank.StoredLiftProduct

/-! Convert the returned adjoints to additive updates on the original
weights. The output does not depend on a test direction. -/
noncomputable section
namespace DyadicRank.StoredLift
open StoredBit.Stream StoredReuse.Machine
open StoredBit (opened)
variable {q n r k : ℕ}

def tangent (n r : ℕ) (u : List ℕ) (v d : Weight q) (j : ℕ) : ZMod q :=
  if j < address r then changeBy v d (factors n u ((j-1)/2)) else 0

theorem tangent_at (n : ℕ) (u : List ℕ) (v d : Weight q) {i : ℕ} (hi : i < r) :
    tangent n r u v d (address i) = changeBy v d (factors n u i) := by
  rw [tangent,ite_eq_left (show address i < address r by unfold address; omega),
    show (address i - 1)/2 = i by unfold address; omega]

theorem tangent_active (n : ℕ) (u : List ℕ) (v d : Weight q) {i : ℕ} (hi : i < r)
    (hc : n ≤ i % (2*n) ∨ opened u + 2 ≤ i / (2*n)) :
    tangent n r u v d (address i) = 0 := by
  rw [tangent_at n u v d hi]
  rcases hc with h|h
  · simp [factors,Nat.not_lt.mpr h,changeBy]
  · rw [unused h,changeBy]

def distribute (n : ℕ) (u : List ℕ) (v : Weight q) :
    List ℕ → List (ZMod q) → Updates q
  | j :: js, g :: gs => scatter v (factors n u ((j-1)/2)) g ++ distribute n u v js gs
  | _, _ => []

theorem distribute_dot (n r : ℕ) (u : List ℕ) (v d : Weight q)
    (js : List ℕ) (gs : List (ZMod q)) (hj : ∀ j ∈ js, j < address r) :
    applyTo d (distribute n u v js gs) = dot (tangent n r u v d) js gs := by
  induction js generalizing gs with
  | nil => simp [distribute,applyTo,dot]
  | cons j js ih =>
    cases gs with
    | nil => rfl
    | cons g gs =>
      rw [distribute,apply_append,scatter_spec,ih gs (fun i hi => hj i
        (List.mem_cons_of_mem _ hi)),dot,tangent,ite_eq_left (hj j List.mem_cons_self)]

theorem pull_spec (n anchor : ℕ) (u : List ℕ) (v d : Weight q) (t : Code (ZMod q))
    (h : legal (t ++ ports (assign n anchor u v) r))
    (hk : k ∈ live (t ++ ports (assign n anchor u v) r)) :
    let a := ports (assign n anchor u v) r
    let z := reply t k (query n r) a
    applyTo d (distribute n u v (query n r) z.2) =
      flow (tangent n r u v d) (t ++ a) k := by
  dsimp only
  refine (distribute_dot n r u v d _ _ ?_).trans (dot_reply _ _ t h hk ?_ ?_)
  · intro j hj
    have hj' := (bounds (query_live (assign n anchor u v) hj)).2
    rw [(ports_spec _ _).1] at hj'
    omega
  · intro j hj
    exact ite_eq_right (Nat.not_lt.mpr hj)
  · exact fun _ hi hc => tangent_active n u v d hi (.inl hc)

end DyadicRank.StoredLift
