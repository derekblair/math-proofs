import URMPreorderStop

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder
open URMTreewidth
open Forest.Stream.Returns (Head)
variable {b d : ℕ}

/-- A visit certificate rules out a stalled header and an early
stop before each of the specified dispatches. -/
def Visits : ℕ → Cursor b d → Prop
  | 0, _ => True
  | i+1, v => (v.bank.isSome && header v.input.live) = true ∧ Visits i (step v)

theorem visits_add (i j : ℕ) (x : Cursor b d)
    (a : Visits i x) (b : Visits j (run i x)) : Visits (i+j) x := by
  induction i generalizing x with
  | zero => rw [zero_add]; exact b
  | succ i ih =>
    rw [Nat.succ_add]
    rw [Visits] at a ⊢
    exact ⟨a.1,ih (step x) a.2 b⟩

theorem visits_prefix (c : NiceTD (Bus d)) (r : Bank (b+1) d)
    (xs f dst s g : List Bool) (p : ℕ) :
    Visits c.nodeCount ⟨some r,⟨treeBits c ++ xs,f⟩,dst,⟨s,g⟩,p⟩ := by
  induction c generalizing r xs f dst s g p with
  | leaf => exact ⟨rfl,True.intro⟩
  | introV _ c ih | forgetV _ c ih | introE _ _ c ih =>
    rw [NiceTD.nodeCount,Visits]
    refine ⟨rfl,?_⟩
    simp only [treeBits,List.cons_append,List.append_assoc,step,name_eq]
    exact ih _ _ _ _ _ _ _
  | join l u il iu =>
    rw [NiceTD.nodeCount,Visits]
    refine ⟨rfl,?_⟩
    simp only [treeBits,List.cons_append,List.append_assoc,step,save_eq]
    apply visits_add l.nodeCount u.nodeCount
    · exact il _ _ _ _ _ _ _
    · rw [run_prefix,resume_frame]
      exact iu _ _ _ _ _ _ _

theorem drain_visits (n : ℕ) (v : Cursor b d) (p : ℕ) (ok : Visits n v) :
    drain b d (encode v p) = drain b d (drive b d n (encode v p)) := by
  induction n generalizing v p with
  | zero => rfl
  | succ i ih =>
    rw [Visits] at ok
    have go : available (encode v p) = true := ok.1
    rw [drain b d (encode v p),dif_pos go,drive,cycle_eq]
    exact ih (step v) _ ok.2

theorem drain_eq (c : NiceTD (Bus d)) (r : Bank (b+1) d) (xs f g : List Bool) :
    let x := load r ⟨treeBits c ++ xs,f⟩ g
    drain (b+1) d x = drive (b+1) d c.nodeCount x := by
  intro x
  let v := beginAt r ⟨treeBits c ++ xs,f⟩ g
  have ok : Visits c.nodeCount v := visits_prefix c r xs f [] [] g 0
  unfold x
  rw [load_eq,drain_visits c.nodeCount v _ ok,drive_eq]
  have halt : run c.nodeCount v = finishAt c r xs f g := complete c r xs f g
  rw [halt,drain,dif_neg (by simp [available,encode,finishAt])]

def supply (r : Bank b d) (x : Head) (g : List Bool) :=
  let y := drain b d (load r x g)
  let z := place (tapes y)
  (z.1,z.2+y.traffic)

theorem supply_eq (c : NiceTD (Bus d)) (r : Bank (b+1) d) (xs f g : List Bool) :
    let x : Head := ⟨treeBits c ++ xs,f⟩
    supply r x g = deliver r c.nodeCount x g := by
  simp only [supply,drain_eq,deliver]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.visits_add
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.visits_prefix
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.drain_visits
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.drain_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.supply_eq
