import HasseRouteWords
import HasseRowRoute

/-! Index a repeated row without expanding it. The quotient selects
the source file, the remainder selects the test or an instruction of
the body. One final failed test belongs to no successful row. -/
namespace HasseCounting.Stack.Packed
open Replay.Actions

def turns (n : ℕ) (zs : List ℕ) := (List.range n).flatMap fun _ => zs

theorem turns_succ (n : ℕ) (zs : List ℕ) :
    turns (n+1) zs = turns n zs ++ zs := by
  rw [turns,List.range_succ,List.flatMap_append,List.flatMap_singleton]; rfl

theorem turns_add (n k : ℕ) (zs : List ℕ) :
    turns (n+k) zs = turns n zs ++ turns k zs := by
  induction k with
  | zero => exact (List.append_nil _).symm
  | succ k ih =>
    rw [Nat.add_succ,turns_succ,ih,turns_succ,List.append_assoc]

theorem turns_length (n : ℕ) (zs : List ℕ) :
    (turns n zs).length = n * zs.length := by
  induction n with
  | zero => rw [Nat.zero_mul]; rfl
  | succ n ih => rw [turns_succ,List.length_append,ih,Nat.succ_mul]

private theorem turns_at {n i k j : ℕ} {zs : List ℕ} (row : i < n)
    (col : k < zs.length) (pos : k + i*zs.length = j) :
    (turns n zs)[j]? = zs[k]? := by
  have eq : turns n zs = (turns i zs ++ zs) ++ turns (n-(i+1)) zs := by
    rw [← turns_succ,← turns_add,Nat.add_sub_of_le (show i+1 ≤ n from row)]
  have fits : j < (turns i zs ++ zs).length := by
    rw [List.length_append,turns_length]
    omega
  rw [eq,List.getElem?_append_left fits,
    List.getElem?_append_right (by rw [turns_length]; omega),turns_length,
    show j-i*zs.length = k by omega]

variable {K : Type} [DecidableEq K] {p : Flow K} {c : Code K Bool}

theorem row_words {n w z : ℕ} {head : ℕ → Memory K} {body : ℕ → Route p} {zs : List ℕ}
    (len : zs.length = w)
    (test : ∀ i ≤ n, stamp c (unpack (head i)) = if n-i = 0 then 5 else z)
    (each : ∀ i < n, (body i).Spells zs) :
    (rowRoute c n w head body).Spells (turns n (z :: zs) ++ [5]) := by
  have size : (turns n (z :: zs)).length = n*(w+1) := by
    rw [turns_length,List.length_cons,len]
  refine ⟨by rw [List.length_append,size]; rfl,?_⟩
  intro J addr next j lt
  change j < n*(w+1)+1 at lt
  let i := j / (w+1)
  let k := j % (w+1)
  have pos : k + i*(w+1) = j := by
    rw [Nat.mul_comm i]
    exact Nat.mod_add_div j (w+1)
  have rem : k < w+1 := Nat.mod_lt _ (Nat.succ_pos _)
  dsimp only [rowRoute]
  by_cases row : i < n
  · have endRow := Nat.mul_le_mul_right (w+1) (show i+1 ≤ n from row)
    rw [Nat.succ_mul] at endRow
    have hit : (turns n (z :: zs))[j]? = (z :: zs)[k]? :=
      turns_at row (by rw [List.length_cons,len]; exact rem)
        (by rw [List.length_cons,len]; exact pos)
    rw [List.getElem?_append_left (by rw [size]; omega),hit]
    by_cases zero : k = 0
    · rw [ite_eq_left zero]
      have word : stamp c (unpack (head (j/(w+1)))) = z := by
        rw [test (j/(w+1)) row.le,ite_eq_right (show ¬ n-j/(w+1) = 0 by omega)]
      simp only [Flow.code,jump_stamp,word]
      rw [zero]; rfl
    · rw [ite_eq_right zero]
      have place : (z :: zs)[k]? = zs[k-1]? := by
        obtain ⟨r, hr⟩ : ∃ r, k = r+1 := ⟨k-1, by omega⟩
        rw [hr, show r+1-1 = r by omega]
        rfl
      rw [place]
      have h := each i row
      exact h.2 (fun x => addr (.inr x)) (addr (.inl ())) (k-1)
        (by rw [← h.1,len]; omega)
  · have last := Nat.mul_le_mul_right (w+1) (not_lt.mp row)
    have zero : k = 0 := by omega
    have eq : i = n := by
      by_contra ne
      have big := Nat.mul_le_mul_right (w+1) (show n+1 ≤ i by omega)
      rw [Nat.succ_mul] at big
      omega
    rw [List.getElem?_append_right (by rw [size]; omega),size,
      show j-n*(w+1) = 0 by omega,ite_eq_left zero]
    have stop : stamp c (unpack (head (j/(w+1)))) = 5 := by
      rw [test (j/(w+1)) eq.le,ite_eq_left (show n-j/(w+1) = 0 by rw [show j/(w+1) = i from rfl, eq]; omega)]
    simp only [Flow.code,jump_stamp,stop]
    rfl

end HasseCounting.Stack.Packed
