import MathProofs.DyadicRank.StoredNetRun

/-! In a layer only the completed results stay live. Its storage
budget is the sum of the formula sizes, also for an empty layer. -/
namespace DyadicRank.StoredNet
open Tape (Formula Code run)
open Tape.Formula (File slot size value)
open Tape.Ram (SimpleFormula)
variable {I J K : Type} {k : ℕ}

def weight (xs : List (Formula I)) := (xs.map size).sum

theorem weight_cons (a : Formula I) (xs : List (Formula I)) :
    weight (a::xs) = a.size + weight xs := by simp only [weight,List.map_cons,List.sum_cons]

theorem length_le (xs : List (Formula I)) : xs.length ≤ weight xs := by
  induction xs with
  | nil => exact le_rfl
  | cons a xs ih =>
    have := StoredSynth.scratch a
    rw [List.length_cons,weight_cons]
    omega

def rows (f : I → File J k) : List (Formula I) → ℕ → Code (File J k) → Code (File J k)
  | [], _, u => u
  | a::xs, s, u => write f a s (rows f xs (s+1) u)

theorem rows_size (f : I → File J k) (xs : List (Formula I)) (s : ℕ)
    (hx : ∀ a ∈ xs, SimpleFormula a) : Sized (rows f xs s) (weight xs) := by
  induction xs generalizing s with
  | nil => exact fun u hu => ⟨hu,(Nat.zero_add _).symm⟩
  | cons a xs ih =>
    rw [weight_cons]
    exact (write_size f a (hx a List.mem_cons_self) s).chain
      (ih (s+1) fun b h => hx b (List.mem_cons_of_mem _ h))

theorem rows_run [DecidableEq J] [CommRing K] (f : I → File J k) (xs : List (Formula I)) (s : ℕ)
    (hf : ∀ i, Live s (f i)) (hs : s+weight xs ≤ k+1) (x : File J k → K) :
    ∃ y : File J k → K, (∀ u, run (rows f xs s u) x = run u y) ∧ Keeps s x y ∧
      ∀ (i : ℕ) (hi : i < xs.length), y (slot J k (s+i)) = value (x ∘ f) xs[i] := by
  induction xs generalizing s x with
  | nil => exact ⟨x,fun _ => rfl,fun _ _ => rfl,fun i hi => (Nat.not_lt_zero i hi).elim⟩
  | cons a xs ih =>
    rw [weight_cons] at hs
    have := StoredSynth.scratch a
    obtain ⟨y,ra,ka,va⟩ := write_run f a s hf (by omega) x
    obtain ⟨z,rb,kb,vb⟩ := ih (s+1) (fun i => (hf i).weaken (Nat.le_succ _)) (by omega) y
    refine ⟨z,fun u => (ra _).trans (rb u),ka.chain kb (Nat.le_succ _),?_⟩
    intro i hi
    cases i with
    | zero => exact (kb _ (live_slot (Nat.lt_succ_self s) (by omega))).trans va
    | succ i =>
      have hv : y ∘ f = x ∘ f := funext (fun l => ka _ (hf l))
      rw [List.getElem_cons_succ,show s+i.succ = s+1+i by omega,vb i (Nat.lt_of_succ_lt_succ hi),hv]

end DyadicRank.StoredNet
