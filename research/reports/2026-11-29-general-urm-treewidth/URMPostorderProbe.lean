import URMPostorderCollect

namespace URMForestLift.Reduction.Summary.Bits.Program.Post.Binary
open URMChoice
variable {b d w n : ℕ}

def probeFee (b d w : ℕ) := 16*stateBits b+1 + 1 + 4*rowBits b d w

/-- Compare each key, AND with its presence bit and select the
first hit. Even a successful probe pays for the remaining slots. -/
def seek (k : Address b) : Tape b d w → Block (Option (Payload b d w))
  | [] => ⟨none,0⟩
  | x::xs =>
    let t := seek k xs
    let h := same (data x).1 k
    ⟨if x.isSome && h.bits then some (data x).2 else t.bits,
      t.gates + (h.gates + 1 + 4*rowBits b d w)⟩

theorem seek_gates (k : Address b) (xs : Tape b d w) :
    (seek k xs).gates = xs.length * probeFee b d w := by
  induction xs with
  | nil => simp [seek]
  | cons x xs ih => simp only [seek,ih,same,probeFee,List.length_cons,Nat.succ_mul]

theorem seek_eq (e : Book b) (k : State b) (hk : Good k) (n : ℕ) (xs : File b)
    (ok : Fits d w n xs) (nd : (xs.map Prod.fst).Nodup) :
    (seek (e.addr k) (fill n (batch e d w xs))).bits =
      (URMChoice.eval (probe k) xs).map (load d w (coeffBits b d)) := by
  induction n generalizing xs with
  | zero =>
    have len := ok.1
    rw [List.eq_nil_of_length_eq_zero (by omega : xs.length = 0)]
    rfl
  | succ n ih =>
    cases xs with
    | nil =>
      rw [show batch e d w [] = [] from rfl,fill_empty]
      exact ih [] ⟨Nat.zero_le _,by simp⟩ (by simp)
    | cons x xs =>
      obtain ⟨j,v⟩ := x
      have good : Good j := (ok.2 _ List.mem_cons_self).1
      have tail : Fits d w n xs :=
        ⟨Nat.le_of_succ_le_succ ok.1,fun _ h => ok.2 _ (List.mem_cons_of_mem _ h)⟩
      rw [List.map_cons,List.nodup_cons] at nd
      rw [eval_cons,show batch e d w ((j,v)::xs) = encode e d w (j,v)::batch e d w xs from rfl,
        fill_cons,seek]
      by_cases h : j = k
      · have test := (same_addr e good hk).mpr h
        have miss : k ∉ xs.map Prod.fst := h ▸ nd.1
        simp only [encode,data,Option.getD_some,Option.isSome_some,test,Bool.and_self,
          ite_eq_left h,probe_missing _ _ miss,plus_none,Option.map_some,ite_true]
      · have test := Bool.eq_false_iff.mpr (mt (same_addr e good hk).mp h)
        simp only [encode,data,Option.getD_some,Option.isSome_some,test,Bool.and_false,
          ite_eq_right h,Bool.false_eq_true,ite_false]
        exact ih xs tail nd.2

def observe (a : Payload b d w) : ℤ × (ℕ → ℤ) :=
  (a.1.toInt, fun i => if h : i < d+1 then (a.2 ⟨i,h⟩).toInt else 0)

noncomputable def exactValue (a : Value Poly) := (a.1,fun i => a.2.coeff i)

theorem read_answer (k : State b) (xs : File b) (ok : Fits d w n xs)
    (nd : (xs.map Prod.fst).Nodup) :
    let ans := URMChoice.eval (probe k) xs
    (ans.map (load d w (coeffBits b d))).map (observe (b := b)) = ans.map exactValue := by
  intro ans
  by_cases mem : k ∈ xs.map Prod.fst
  · obtain ⟨⟨j,v⟩,hv,rfl⟩ := List.mem_map.mp mem
    have h := read_load (ok.2 _ hv)
    unfold ans
    rw [probe_stored j v xs nd hv]
    exact congrArg some (Prod.ext h.1 (funext h.2))
  · unfold ans
    rw [probe_missing k xs mem]
    rfl

end URMForestLift.Reduction.Summary.Bits.Program.Post.Binary

#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.seek_gates
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.seek_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.read_answer
