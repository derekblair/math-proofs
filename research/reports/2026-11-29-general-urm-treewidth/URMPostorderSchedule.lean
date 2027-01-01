import URMPostorderPeak

namespace URMForestLift.Reduction.Summary.Bits.Program.Post
open URMChoice URMTreewidth

variable {V : Type} [DecidableEq V] {t : ℕ} {G : SimpleGraph V} {td : NiceTD V}

/-- A single frame size bound supplied by the input dimensions.
A zero edge count is allowed. -/
def allowance (t B : ℕ) (td : NiceTD V) :=
  states (t+1) * rowBits (t+1) td.nodeCount (Nat.log 2 td.introEdges.card + 1 + B)

theorem frame_bound (a : Input V) (h : td.RootValid G t) (B : ℕ)
    (hw : ∀ e ∈ td.introEdges, (a.weight e).natAbs ≤ 2^B) :
    width (instructions a t td) ≤ allowance t B td := by
  have price : total Storage.price (instructions a t td) <
      2^(Nat.log 2 td.introEdges.card + 1 + B) :=
    Storage.price_bound a h.1 (fun _ => 0) B hw
  have score : scoreBits (instructions a t td) ≤ Nat.log 2 td.introEdges.card + 1 + B :=
    Nat.log_lt_of_lt_pow' (by omega) price
  have size : count (instructions a t td) = td.nodeCount := schedule_nodes a td _
  unfold width allowance
  rw [size]
  apply Nat.mul_le_mul_left
  unfold rowBits
  omega

/-- Include the last read of the root frame. Every access in the
statement is a transfer on the completed-table file. -/
theorem scheduled_stack (a : Input V) (h : td.RootValid G t) (B : ℕ)
    (hw : ∀ e ∈ td.introEdges, (a.weight e).natAbs ≤ 2^B) :
    let s := instructions a t td
    let p := compile (Polynomial.X : Poly) s
    let space := (Postorder.rank p + 1) * width s
    space ≤ (Nat.log 2 td.nodeCount + 1) * allowance t B td ∧
    ∃ (pack : File (t+1) → List Bool) (unpack : List Bool → File (t+1))
        (bs : List Bool) (q : ℕ),
      Postorder.interpret (width s) pack unpack (Postorder.script p) [] = some bs ∧
      Postorder.Replay (Local (count s) (scoreBits s)) pack space
        (Postorder.script p) [] q bs ∧
      Postorder.Path space bs (2*bs.length) [] ∧
      q + 2*bs.length = 4 * td.nodeCount * width s ∧
      q + 2*bs.length ≤ 4 * td.nodeCount * allowance t B td ∧
      URMChoice.eval (probe (key (initial (t+1)))) (unpack bs) =
        solve (Polynomial.X : Poly) s := by
  intro s p space
  have size : count s = td.nodeCount := schedule_nodes a td (fun _ => 0)
  have frame : width s ≤ allowance t B td := frame_bound a h B hw
  have leaves : Postorder.leaves p ≤ td.nodeCount :=
    (compiled_leaves (Polynomial.X : Poly) s).trans size.le
  obtain ⟨cap,_,_,pack,unpack,q,fixed,_,out,last,path,work,answer⟩ := table_stack s
  let bs := pack (table p)
  have len : bs.length = width s := fixed _
  have room : bs.length ≤ space := by
    rw [len]
    exact le_mul_of_one_le_left (Nat.zero_le _) (Nat.succ_pos _)
  have drain : Postorder.Path space bs (2*bs.length) [] := by
    simpa only [List.append_nil] using Postorder.read (cap := space) bs [] (by simpa using room)
  have cost : q + 2*bs.length = 4 * td.nodeCount * width s := by
    rw [len,← size]
    exact work
  refine ⟨Nat.mul_le_mul (cap.trans (Nat.add_le_add_right (Nat.log_mono_right leaves) 1)) frame,
    pack,unpack,bs,q,out,path,drain,cost,cost.le.trans (Nat.mul_le_mul_left _ frame),?_⟩
  unfold bs p
  rw [last]
  exact answer

end URMForestLift.Reduction.Summary.Bits.Program.Post

#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.frame_bound
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.scheduled_stack
