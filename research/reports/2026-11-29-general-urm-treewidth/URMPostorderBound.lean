import URMPostorderMachine

namespace URMForestLift.Reduction.Summary.Bits.Program.Post.Binary
open URMChoice URMTreewidth
variable {b d w : ℕ}

noncomputable def script (e : Book b) (d w : ℕ) (t : Tree b) :=
  code e d w (Postorder.script (compile (Polynomial.X : Poly) t))

noncomputable def evaluate (e : Book b) (d w : ℕ) (t : Tree b) :=
  run (e.addr (key (initial b))) (script e d w t) []

def gateBudget (b d w : ℕ) := d*nodeFee b d w + rootFee b d w

/-- No input-side choice of a variable width at each node. -/
theorem tree_bound (e : Book b) (t : Tree b) (hd : count t = d)
    (hw : total Storage.price t < 2^w) :
    let r := evaluate e d w t
    (script e d w t).length = d ∧
    r.answer.map observe = (solve (Polynomial.X : Poly) t).map exactValue ∧
    r.gates ≤ gateBudget b d w ∧ r.traffic = 4*d*Frame b d w ∧
    r.peak ≤ workSpace b d w (Nat.log 2 d + 1) := by
  intro r
  let p := compile (Polynomial.X : Poly) t
  let cap := Nat.log 2 d + 1
  have size : (Postorder.script p).length = d := (script_length _ t).trans hd
  have leaves : Postorder.leaves p ≤ d := (compiled_leaves _ t).trans hd.le
  have fit : Postorder.rank p < cap :=
    Nat.lt_succ_of_le ((Postorder.rank_log p).trans (Nat.log_mono_right leaves))
  have trace : Postorder.Run (Local d w) cap (Postorder.script p) [] [table p] :=
    Postorder.execute p (all_nodes t hd.le hw) [] (by simpa only [List.length_nil,zero_add])
  have short (op : Inst b) (h : op ∈ Postorder.script p) : Short (bank e d w op) :=
    banks_short e d w t _ (List.mem_map.mpr ⟨op,h,rfl⟩)
  let k := key (initial b)
  obtain ⟨last,ans,fee,time,space⟩ :=
    machine e trace short (by simp [Ready]) (e.addr k) (table p) rfl
  have read := seek_eq e k (initial_good b) _ _ last (table_distinct p)
  rw [size] at fee time
  refine ⟨List.length_map _ |>.trans size,?_,fee,?_,space⟩
  · have result : r.answer = (URMChoice.eval (probe k) (table p)).map
        (load d w (coeffBits b d)) := ans.trans read
    rw [result]
    exact read_answer k _ last (table_distinct p)
  · simp only [List.length_nil,mul_zero,zero_mul,add_zero,List.map_nil] at time
    exact time

variable {V : Type} [DecidableEq V] {t : ℕ} {G : SimpleGraph V} {td : NiceTD V}

def objectiveBits (td : NiceTD V) (B : ℕ) := Nat.log 2 td.introEdges.card + 1 + B

/-- Resident-bank accounting includes all instruction inputs and the
address queried at the root in addition to the evaluator workspace. -/
theorem scheduled_bound (e : Book (t+1)) (a : Input V) (h : td.RootValid G t) (B : ℕ)
    (hw : ∀ i ∈ td.introEdges, (a.weight i).natAbs ≤ 2^B) :
    let b := t+1
    let d := td.nodeCount
    let w := objectiveBits td B
    let s := instructions a t td
    let z := script e d w s
    let r := run (e.addr (key (initial b))) z []
    r.answer.map observe = (solve (Polynomial.X : Poly) s).map exactValue ∧
    r.gates + r.traffic ≤ gateBudget b d w + 4*d*Frame b d w ∧
    stateBits b + z.length*bankBits b d w + r.peak ≤
      stateBits b + d*bankBits b d w + workSpace b d w (Nat.log 2 d + 1) := by
  intro b d w s z r
  obtain ⟨size,ans,fee,time,space⟩ := tree_bound e s
    (schedule_nodes a td (fun _ => 0)) (w := w) (Storage.price_bound a h.1 _ B hw)
  exact ⟨ans,Nat.add_le_add fee time.le,Nat.add_le_add
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ size.le) _) space⟩

end URMForestLift.Reduction.Summary.Bits.Program.Post.Binary

#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.tree_bound
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.scheduled_bound
