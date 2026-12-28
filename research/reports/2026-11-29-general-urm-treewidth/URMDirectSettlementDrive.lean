import URMDirectSettlementPause

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct
open KeyBits

/-- A successful head execution with the actual outgoing cells
and meter. Keep a reserve for the idle tapes at every observation.
The length of each incoming free tail is charged separately. -/
def WithinTransfer (mode : Mode) (src dst : List Bool) (n : ℕ) (r : Transfer)
    (idle cap : ℕ) :=
  ∀ f g : List Bool, ∃ (i : ℕ) (a d : List Bool),
    drive mode i ⟨src,f⟩ ⟨dst,g⟩ n = some ⟨⟨r.rest,a⟩,⟨r.out,d⟩,r.cost⟩ ∧
    a.length ≤ f.length + src.length ∧ d.length ≤ g.length ∧
    ∀ j, pairExtent (pauseTransfer mode j ⟨src,f⟩ ⟨dst,g⟩) + idle ≤ cap + f.length + g.length

theorem within_matches {mode : Mode} {src dst : List Bool} {n : ℕ} {r : Transfer}
    {idle cap i reads writes : ℕ}
    (ok : ∀ f g, Matches (drive mode i ⟨src,f⟩ ⟨dst,g⟩ n) r f g reads writes)
    (len : reads ≤ src.length) (space : src.length + r.out.length + idle ≤ cap) :
    WithinTransfer mode src dst n r idle cap := by
  intro f g
  obtain ⟨a,d,eq,left,right⟩ := ok f g
  refine ⟨i,a,d,eq,by omega,by omega,?_⟩
  intro j
  have h := (drive_room mode i ⟨src,f⟩ ⟨dst,g⟩ n eq).2 j
  change _ ≤ src.length + f.length + g.length + r.out.length at h
  omega

theorem within_seal (src dst : List Bool) (n idle cap : ℕ)
    (ok : ∃ i, src = tag i [])
    (space : src.length + (sealMarks src dst n).out.length + idle ≤ cap) :
    WithinTransfer .unary src (true::false::dst) (n+4) (sealMarks src dst n) idle cap := by
  obtain ⟨i,rfl⟩ := ok
  exact within_matches (i := i+1) (reads := i+1) (writes := 2*i)
    (fun f g => unary_head i [] f (true::false::dst) g (n+4))
    (by simp only [tag_length,List.length_nil] <;> omega) space

theorem within_marked (src dst : List Bool) (n idle cap : ℕ)
    (ok : ∃ xs, src = cells xs [false])
    (space : src.length + (turn true src dst n).out.length + idle ≤ cap) :
    WithinTransfer .marked src dst n (turn true src dst n) idle cap := by
  obtain ⟨xs,rfl⟩ := ok
  exact within_matches (i := xs.length+1) (reads := 2*xs.length+1) (writes := 2*xs.length)
    (fun f g => marked_head xs [] f dst g n)
    (by simp only [cells_length,List.length_cons,List.length_nil] <;> omega) space

theorem within_plain (src dst : List Bool) (n idle cap : ℕ)
    (ok : ∃ xs, src = cells xs [false])
    (space : src.length + (turn false src dst n).out.length + idle ≤ cap) :
    WithinTransfer .plain src dst n (turn false src dst n) idle cap := by
  obtain ⟨xs,rfl⟩ := ok
  exact within_matches (i := xs.length+1) (reads := 2*xs.length+1) (writes := xs.length)
    (fun f g => plain_head xs [] f dst g n)
    (by simp only [cells_length,List.length_cons,List.length_nil] <;> omega) space

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.within_matches
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.within_seal
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.within_marked
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.within_plain
