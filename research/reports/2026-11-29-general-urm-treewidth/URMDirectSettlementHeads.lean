import URMDirectSettlementDrive
import URMDirectSettlement

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct
open KeyBits Linker.Template
variable {b : ℕ}

/-- Keep each consumed source's original extent after its stop.
Both destination bits of each seal and the pile stop are present
at the first observation of the corresponding transfer. -/
def settlementHeads (a : Archive) (z : Bank) :=
  let k := sealMarks z.rows z.keys z.cost
  let u := sealMarks z.items z.acts k.cost
  let r := turn true k.out a.bits u.cost
  let s := turn true u.out r.out r.cost
  let t := turn false z.pile [false] (s.cost+2)
  let cap := settleCells a z
  WithinTransfer .unary z.rows (true::false::z.keys) (z.cost+4) k
    (a.bits.length+z.pile.length+z.items.length+z.acts.length) cap ∧
  WithinTransfer .unary z.items (true::false::z.acts) (k.cost+4) u
    (a.bits.length+z.pile.length+z.rows.length+k.out.length) cap ∧
  WithinTransfer .marked k.out a.bits u.cost r
    (z.pile.length+z.rows.length+z.items.length+u.out.length) cap ∧
  WithinTransfer .marked u.out r.out r.cost s
    (z.pile.length+z.rows.length+z.items.length+k.out.length) cap ∧
  WithinTransfer .plain z.pile [false] (s.cost+2) t
    (z.rows.length+z.items.length+k.out.length+u.out.length+s.out.length) cap

theorem settle_heads {α : Type} {p : Codec α} {xs : List (State b)} {ys : List α}
    {step : Bank → Bank} (fits : Acts p xs ys step) (a : Archive) :
    settlementHeads a (step fresh) := by
  obtain ⟨c,eq,_⟩ := fits fresh
  have rows : ∃ i, (step fresh).rows = tag i [] := by
    rw [eq]
    exact ⟨xs.length,ones_stop _ _⟩
  have items : ∃ i, (step fresh).items = tag i [] := by
    rw [eq]
    exact ⟨ys.length,ones_stop _ _⟩
  have keys (n : ℕ) : ∃ s, (sealMarks (step fresh).rows (step fresh).keys n).out =
      cells s [false] := by
    rw [eq]
    simp only [painted,fresh,ones_stop,seal_body]
    exact ⟨_,rfl⟩
  have acts (n : ℕ) : ∃ s, (sealMarks (step fresh).items (step fresh).acts n).out =
      cells s [false] := by
    rw [eq]
    simp only [painted,fresh,ones_stop,seal_body]
    exact ⟨_,rfl⟩
  have pile : ∃ s, (step fresh).pile = cells s [false] := by
    rw [eq]
    exact ⟨flipped xs,rfl⟩
  unfold settlementHeads
  refine ⟨within_seal _ _ _ _ _ rows ?_,within_seal _ _ _ _ _ items ?_,
    within_marked _ _ _ _ _ (keys _) ?_,within_marked _ _ _ _ _ (acts _) ?_,
    within_plain _ _ _ _ _ pile ?_⟩
  all_goals simp only [settleCells] <;> omega

/-- Release on the same measured archive. The destination is
initially empty and the earlier writing charge remains available. -/
theorem release_room (a : Archive) (xs : List Bool) (added : Adds ⟨[false],2⟩ xs a) :
    WithinTransfer .plain a.bits [] a.cost (release a []) 0 (release a []).cost := by
  have bits : a.bits = cells xs.reverse [false] := added.1
  apply within_plain _ _ _ _ _ ⟨xs.reverse,bits⟩
  simp only [release,bits,turn_plain,cells_length,List.length_reverse,List.length_append,
    List.length_nil,List.length_cons]
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.settle_heads
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.release_room
