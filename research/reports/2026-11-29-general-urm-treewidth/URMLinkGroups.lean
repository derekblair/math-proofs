import URMLinkReader

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Template
open KeyBits KeyBits.Canon URMChoice URMTreewidth

variable {V : Type} [LinearOrder V] [Fintype V] {b w n m t : ℕ}

/-- Canonicalization changes the fields but preserves the dimensions.
Thus the key length bound applies to each incoming raw payload. -/
theorem raw_bound (m : ℕ) (tree : Tree b) :
    ((series (payloadField b)).write (rawInput m tree)).length ≤
      1 + attempts b * (1 + keyWidth b) := by
  let X := (base m : Word m)
  have eq := incoming_labels X tree
  have len : (rawRows X tree).length = (incoming (compile X tree)).length := by
    simpa only [mapKeys,List.length_map] using congrArg List.length eq
  apply series_bound
  · rw [rawInput,List.length_map]
    exact len.le.trans (incoming_length X tree)
  · intro x hx
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
    have mem : (labelOf z.1,z.2) ∈ incoming (compile X tree) := by
      rw [← eq]
      exact List.mem_map.mpr ⟨z,hz,rfl⟩
    have good : Good (labelOf z.1) := incoming_good X tree _ mem
    have size := key_length (labelOf z.1) good
    simp only [payloadField,payload,encodeKey,tag_length,List.length_ofFn] at size ⊢
    exact size

def groupLimit (b d : ℕ) := 1 + branches b * (1+d)
def rowLimit (b d : ℕ) := 1 + states b * (1+d)

theorem group_bound (xs : List (Seed w n m)) (le : xs.length ≤ branches b) :
    ((series (seedField w n m)).write xs).length ≤ groupLimit b (seedWidth w n m) :=
  series_bound (seedField w n m) xs (branches b) (seedWidth w n m) le (fun x _ => (seed_length x).le)

theorem fixed_bound (w n : ℕ) (xs : Rows (State b) (Word m)) (le : xs.length ≤ branches b) :
    ((series (seedField w n m)).write (fixedSeeds w n xs)).length ≤
      groupLimit b (seedWidth w n m) := by
  apply group_bound
  rw [fixedSeeds,List.length_map]
  exact le

theorem edge_bound (n m : ℕ) (e : Bus w) (x y : Fin b) (u : State b) :
    ((series (seedField w n m)).write (edgeSeeds n m e x y u)).length ≤
      groupLimit b (seedWidth w n m) := by
  apply group_bound
  simp only [edgeSeeds,List.length_append,List.length_map]
  exact (Nat.add_le_add (option_length (Edge.branch u.2.2 x y false))
    (option_length (Edge.branch u.2.2 x y true))).trans (two_branches b)

/-- Charge the framing even for a child row with no continuations.
Apply the same lemma to the second child inside each left group. -/
theorem row_bound {α : Type} (p : Codec α) (m : ℕ) (c : NiceTD V) (f : V → Fin (t+1))
    (g : State (t+1) → α) (d : ℕ)
    (step : ∀ u, Good u → (p.write (g u)).length ≤ d) :
    ((series p).write ((labels m c f).map g)).length ≤ rowLimit (t+1) d := by
  unfold rowLimit
  apply series_bound
  · rw [List.length_map,labels,List.length_map]
    exact table_length (base m : Word m) (schedule (unrestricted V) c f)
  · intro x hx
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hu
    exact step z.1 (table_good (base m : Word m) (schedule (unrestricted V) c f) z hz)

theorem grow_row (b d : ℕ) : d ≤ rowLimit b d := by
  have pos : 1 ≤ states b := by
    unfold states
    exact Nat.succ_le_of_lt (by positivity)
  have le : 1+d ≤ states b * (1+d) := le_mul_of_one_le_left (Nat.zero_le _) pos
  unfold rowLimit
  omega

def nodeLimit (b d : ℕ) := (keyWidth b + d + 10) * 2^attemptBits b

theorem framed_bound (b d : ℕ) :
    2 + (1 + attempts b * (1+keyWidth b)) + rowLimit b (rowLimit b (groupLimit b d)) ≤
      nodeLimit b d := by
  have pos : 1 ≤ states b := by
    unfold states
    exact Nat.succ_le_of_lt (by positivity)
  have ss : states b ≤ states b * states b := le_mul_of_one_le_right (Nat.zero_le _) pos
  have big : states b * states b ≤ attempts b := by
    rw [attempts,← Nat.mul_assoc]
    exact le_mul_of_one_le_right (Nat.zero_le _) ((by decide : 1 ≤ 2).trans (two_branches b))
  have single := ss.trans big
  have one := pos.trans single
  calc
    _ = (4 + 2*states b + 2*(states b * states b)) +
        attempts b * (keyWidth b + d + 2) := by
          unfold rowLimit groupLimit attempts
          ring
    _ ≤ (keyWidth b + d + 10) * attempts b := by
      have le : 4 + 2*states b + 2*(states b * states b) ≤ 8 * attempts b := by omega
      apply (Nat.add_le_add_right le _).trans
      exact le_of_eq (by ring)
    _ ≤ nodeLimit b d := Nat.mul_le_mul_left _ (attempts_power b)

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Template
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Template.raw_bound
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Template.group_bound
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Template.fixed_bound
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Template.edge_bound
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Template.row_bound
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Template.grow_row
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Template.framed_bound
