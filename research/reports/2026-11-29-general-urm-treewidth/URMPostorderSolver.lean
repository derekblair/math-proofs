import URMPostorderLayout

namespace URMForestLift.Reduction.Summary.Bits.Program.Post.Binary
open URMChoice URMTreewidth

def timeBound (b d w : ℕ) :=
  d * dispatchFee b d w + gateBudget b d w +
    (d * (2*cmdBits b w) + 4*d*Frame b d w)

def spaceBound (b d w : ℕ) :=
  resident b d w + (workSpace b d w (Nat.log 2 d + 1) + bankBits b d w + dispatchFee b d w)

def Solves {b d w : ℕ} (L : Library b d w) (k : Address b) (t : Tree b) :=
  let input := commands w t
  let r := drive L k input []
  input.length = d ∧
  r.answer.map observe = (solve (Polynomial.X : Poly) t).map exactValue ∧
  r.gates ≤ d * dispatchFee b d w + gateBudget b d w ∧
  r.traffic = d * (2*cmdBits b w) + 4*d*Frame b d w ∧
  r.gates + r.traffic ≤ timeBound b d w ∧
  resident b d w + r.peak ≤ spaceBound b d w

/-- The same advice works for all shapes, slot names, masks and
weights at fixed dimensions. The library is not built by drive. -/
theorem shared (b d w : ℕ) :
    ∃ (L : Library b d w) (k : Address b), ∀ s : Tree b,
      count s = d → total Storage.price s < 2^w → Solves L k s := by
  obtain ⟨e⟩ := book_exists b
  let k := e.addr (key (initial b))
  refine ⟨library e d w,k,?_⟩
  intro s hd hw
  have h := drive_eq (library e d w) k (commands w s) []
  rw [commands_eq] at h
  obtain ⟨len,answer,cost,time,room⟩ := tree_bound e s hd hw
  have n : (commands w s).length = d := by
    rw [← commands_eq] at len
    simpa only [expandCode,List.length_map] using len
  rw [n] at h
  obtain ⟨output,fee,transfers,peak⟩ := h
  have g := fee.le.trans (Nat.add_le_add_left cost _)
  have u := transfers.trans (congrArg (d*(2*cmdBits b w) + ·) time)
  exact ⟨n,(congrArg (Option.map observe) output).trans answer,g,u,Nat.add_le_add g u.le,
    Nat.add_le_add_left (peak.trans (Nat.add_le_add_right (Nat.add_le_add_right room _) _)) _⟩

/-- The decomposition and every numerical input are quantified
after the common library and address. The cost starts at the
one-hot postorder command tape for the numbered instructions. -/
theorem scheduled_shared {V : Type} [DecidableEq V] (t d m B : ℕ) :
    let b := t+1
    let w := Nat.log 2 m + 1 + B
    ∃ (L : Library b d w) (k : Address b),
    ∀ (td : NiceTD V) (G : SimpleGraph V) (a : Input V),
      td.RootValid G t → td.nodeCount = d → td.introEdges.card = m →
      (∀ i ∈ td.introEdges, (a.weight i).natAbs ≤ 2^B) →
      Solves L k (instructions a t td) := by
  intro b w
  obtain ⟨L,k,h⟩ := shared b d w
  refine ⟨L,k,?_⟩
  intro td G a valid nodes edges hw
  apply h
  · exact (schedule_nodes a td (fun _ => 0)).trans nodes
  · unfold w
    rw [← edges]
    exact Storage.price_bound a valid.1 _ B hw

end URMForestLift.Reduction.Summary.Bits.Program.Post.Binary

#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Solves
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.shared
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.scheduled_shared
