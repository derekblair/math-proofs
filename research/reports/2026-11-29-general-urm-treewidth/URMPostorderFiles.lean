import URMPostorderScratch
import URMPostorderSchedule

namespace URMForestLift.Reduction.Summary.Bits.Program.Post
open URMChoice URMTreewidth
variable {b d w space : ℕ} {pack : File b → List Bool}

/-- Three file capacities. After each operand read, keep the saved
stack unchanged while the other two files perform collection from
empty to empty. The output frame is pushed only after their drain. -/
inductive Files (r : Codec b d w 1) (f : Codec b d w (states b))
    (pack : File b → List Bool) (space : ℕ) :
    List (Postorder.Op (State b) Poly) → List Bool → ℕ → List Bool → Prop where
  | halt {s : List Bool} (room : s.length ≤ space) : Files r f pack space [] s 0 s
  | step {op args xs ops suffix out q k}
      (reduce : Postorder.fire op args = some xs)
      (get : Postorder.Path space (args.flatMap pack ++ suffix) (2*(args.flatMap pack).length) suffix)
      (work : Scratch r f xs k)
      (save : Postorder.Path space suffix (2*(pack (collect xs)).length) (pack (collect xs) ++ suffix))
      (next : Files r f pack space ops (pack (collect xs) ++ suffix) q out) :
      Files r f pack space (op :: ops) (args.flatMap pack ++ suffix)
        (2*(args.flatMap pack).length + k + 2*(pack (collect xs)).length + q) out

theorem replay_files (r : Codec b d w 1) (f : Codec b d w (states b))
    {ops : List (Postorder.Op (State b) Poly)} {start out : List Bool} {q : ℕ}
    (h : Postorder.Replay (Local d w) pack space ops start q out) :
    ∃ u, Files r f pack space ops start u out ∧
      u ≤ q + ops.length * scratchCost b d w (attempts b) := by
  induction h with
  | halt room => exact ⟨0,.halt room,Nat.zero_le _⟩
  | @step op args xs ops suffix out q reduce check get save _ ih =>
    obtain ⟨u,run,bill⟩ := ih
    have small : scratchCost b d w xs.length ≤ scratchCost b d w (attempts b) := by
      unfold scratchCost
      have len : xs.length ≤ attempts b := check.1.1
      gcongr
    refine ⟨_,.step reduce get (scratch r f xs check) save run,?_⟩
    rw [List.length_cons,Nat.succ_mul ops.length]
    omega

variable {V : Type} [DecidableEq V] {t : ℕ} {G : SimpleGraph V} {td : NiceTD V}

/-- Preallocated file cells and transfer units, including the final
read. This does not price local computation, conversion, registers,
or the production of the script. -/
theorem scheduled_files (a : Input V) (h : td.RootValid G t) (B : ℕ)
    (hw : ∀ e ∈ td.introEdges, (a.weight e).natAbs ≤ 2^B) :
    let s := instructions a t td
    let p := compile (Polynomial.X : Poly) s
    let d := count s
    let w := scoreBits s
    let space := (Postorder.rank p + 1) * width s
    let raw := Raw (t+1) d w
    width s ≤ allowance t B td ∧
    space + raw + width s ≤ raw + (Nat.log 2 td.nodeCount + 2) * width s ∧
    ∃ (r : Codec (t+1) d w 1) (f : Codec (t+1) d w (states (t+1)))
        (pack : File (t+1) → List Bool) (unpack : List Bool → File (t+1))
        (bs : List Bool) (u : ℕ),
      Postorder.interpret (width s) pack unpack (Postorder.script p) [] = some bs ∧
      Files r f pack space (Postorder.script p) [] u bs ∧
      Postorder.Path space bs (2*bs.length) [] ∧
      u + 2*bs.length ≤ 4 * td.nodeCount * (raw + (attempts (t+1) + 2) * width s) ∧
      URMChoice.eval (probe (key (initial (t+1)))) (unpack bs) =
        solve (Polynomial.X : Poly) s := by
  intro s p d w space raw
  have size : count s = td.nodeCount := schedule_nodes a td (fun _ => 0)
  have len : (Postorder.script p).length = td.nodeCount := (script_length _ s).trans size
  have leaves : Postorder.leaves p ≤ td.nodeCount :=
    (compiled_leaves (Polynomial.X : Poly) s).trans size.le
  have cells : space ≤ (Nat.log 2 td.nodeCount + 1) * width s :=
    Nat.mul_le_mul_right _ (Nat.add_le_add_right
      ((Postorder.rank_log p).trans (Nat.log_mono_right leaves)) 1)
  obtain ⟨_,pack,unpack,bs,q,run,path,drain,work,_,ans⟩ := scheduled_stack a h B hw
  obtain ⟨r⟩ := codec_exists (t+1) d w 1
  obtain ⟨f⟩ := codec_exists (t+1) d w (states (t+1))
  obtain ⟨u,steps,bill⟩ := replay_files r f path
  refine ⟨frame_bound a h B hw,?_,r,f,pack,unpack,bs,u,run,steps,drain,?_,ans⟩
  · rw [Nat.succ_mul (Nat.log 2 td.nodeCount + 1)]
    omega
  · rw [len] at bill
    calc
      _ ≤ (q + 2*bs.length) + td.nodeCount * scratchCost (t+1) d w (attempts (t+1)) := by omega
      _ = _ := by
        rw [work]
        change 4 * td.nodeCount * Frame (t+1) d w +
          td.nodeCount * scratchCost (t+1) d w (attempts (t+1)) =
          4 * td.nodeCount * (Raw (t+1) d w + (attempts (t+1) + 2) * Frame (t+1) d w)
        unfold scratchCost Raw
        ring

end URMForestLift.Reduction.Summary.Bits.Program.Post

#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.replay_files
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.scheduled_files
