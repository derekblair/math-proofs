import MathProofs.DyadicRank.MomentSepPaths

/-! Both sides keep the entire internal list on the separator.
An entry outside that intersection belongs to exactly one side. -/
namespace DyadicRank.MomentSep
open Route (Input)
variable {n : ℕ} {N : Input n} {S : Finset (Fin n)} {f : Flag n}

def confined (N : Input n) (S : Finset (Fin n)) : Input n :=
  fun x => (N x).filter fun y => decide (x ∈ S ∧ y ∈ S)

theorem row_lengths (x : Fin n) (xs : List (Fin n))
    (hc : ∀ y ∈ xs, x ∉ S → y ∉ S → f x = f y) :
    (xs.filter fun y => decide ((x ∈ S ∨ f x = false) ∧ (y ∈ S ∨ f y = false))).length +
    (xs.filter fun y => decide ((x ∈ S ∨ f x = true) ∧ (y ∈ S ∨ f y = true))).length =
    xs.length + (xs.filter fun y => decide (x ∈ S ∧ y ∈ S)).length := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    have ht := ih (fun z hz => hc z (List.mem_cons_of_mem _ hz))
    by_cases hx : x ∈ S
    · by_cases hy : y ∈ S
      · simp [hx,hy] at ht ⊢
        omega
      · cases b : f y <;> simp [hx,hy,b] at ht ⊢ <;> omega
    · by_cases hy : y ∈ S
      · cases a : f x <;> simp [hx,hy,a] at ht ⊢ <;> omega
      · have he := hc y List.mem_cons_self hx hy
        cases a : f x <;> simp [hx,hy,← he,a] at ht ⊢ <;> omega

theorem sides (hc : Closed N S f) :
    Arena.entries (side N S f false) + Arena.entries (side N S f true) = Arena.entries N + Arena.entries (confined N S) := by
  unfold Arena.entries
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => row_lengths x (N x) (hc x)

def repeats (N : Input n) (S : Finset (Fin n)) :=
  6*(n+1)+Arena.entries N+3*Arena.entries (star N S)+2*Arena.entries (confined N S)

theorem seven_base (hc : Closed N S f) :
    7*(n+1)+3*Arena.entries (star N S)+2*Arena.entries (side N S f false)+2*Arena.entries (side N S f true) =
      (n+1+Arena.entries N)+repeats N S := by
  have h := sides hc
  unfold repeats
  omega

end DyadicRank.MomentSep
