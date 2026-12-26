import URMSequentialInput

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential
open Routing Assembly URMTreewidth URMUnrank
variable {V : Type} [LinearOrder V] [Fintype V] {t : ℕ} {td : NiceTD V} {G : SimpleGraph V}

/-- With sorted positions and the extended input, the caller supplies
no required-edge promise. On a live result the index walk uses the
suffix already exposed by the test. -/
theorem checked_program (h : td.RootValid G t) (B : ℕ) (a : Input V)
    (hw : ∀ e ∈ td.introEdges, (a.weight e).natAbs ≤ 2^B) :
    let E := td.introEdges
    let m := E.card
    let n := Nat.log 2 m + 1 + B
    let f := numbering E
    let r := (generate t B td f).steps
    let z := program t B td f
    let x := fullInput n E a
    let j := (outside E).card
    let y := (guarded n m r j z x).out.value
    (y.live = false ↔ ∀ w, ¬ (uniqueAt G a w).Nonempty) ∧
    (y.live = true →
      let w := score n y.data.objective
      (uniqueAt G a w).Nonempty ∧ (∀ u, (uniqueAt G a u).Nonempty → u ≤ w) ∧
      (∀ i : Fin (m+1), number (m+1) (fieldBits m y.data.residue i) =
        ((uniqueAt G a w).filter (fun M => M.card = i.val)).card) ∧
      ∀ (k : Option ℕ) (Q D : Finset (Sym2 V)), Q ⊆ E → D ⊆ E →
        let u := maps n m r z (pull j x).rest
          (sizeBits m k) (List.finRange m) (flags f Q) (flags f D)
        InverseOn f u.project (fiber (bySize (uniqueAt G a w) k) Q D)) := by
  intro E m n f r z x j y
  have eq : y = checked E a (generate t B td f) := by
    unfold y z
    rw [program_eq]
    exact guarded_eq E a (generate t B td f)
  rw [eq]
  obtain ⟨no,yes⟩ := checked_spec h B a hw
  refine ⟨no,fun live => ?_⟩
  obtain ⟨feas,top,fields,inv⟩ := yes live
  refine ⟨feas,top,fields,fun k Q D hQ hD => ?_⟩
  dsimp only [z,j,x]
  rw [program_eq,bank_suffix,maps_project]
  exact inv k Q D hQ hD

theorem checked_program_cost (t B : ℕ) (td : NiceTD V) (a : Input V) :
    let E := td.introEdges
    let m := E.card
    let n := Nat.log 2 m + 1 + B
    let f := numbering E
    let r := (generate t B td f).steps
    let j := (outside E).card
    let y := guarded n m r j (program t B td f) (fullInput n E a)
    y.bits = record (cellLayout n m) y.out.value ∧
    y.out.gates = j + (if a.required ⊆ E then price n m r else 0) ∧
    y.reads = j + (if a.required ⊆ E then readCost n m r else 0) ∧
    y.writes = (if a.required ⊆ E then writeCost n m r else cellBits n m) := by
  intro E m n f r j y
  have cost := guarded_cost r (generate t B td f).bits (loadBank f a n) (extraBits E a.required)
  unfold y
  rw [program_eq,fullInput]
  by_cases sub : a.required ⊆ E <;>
    simpa only [extraBits_iff,sub,not_true_eq_false,not_false_eq_true,if_true,if_false] using cost

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.checked_program
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.checked_program_cost
