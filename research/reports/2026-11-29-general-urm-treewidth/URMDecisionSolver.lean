import URMDecisionTagRun
import URMJobUniform
import URMSieveRun
import URMRoomReserve

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision
open Routing
open Memory.Frame (marks marks_succ)
open Forest.Stream.Returns (Head putBit getBit)

open URMTreewidth Forest.Stream Dense Assembly URMUnrank Linker Linker.Allocation.Growth

/-- A common exponent and the decoded answers for both directions
of one named problem. The cost conclusion covers the displayed
accounts only. -/
theorem decision_solver :
    ∃ degree : ℕ, ∀ {V : Type} [LinearOrder V] [Fintype V] {t : ℕ} {td : NiceTD V}
      {G : SimpleGraph V}, td.RootValid G t → ∀ (B : ℕ) (a : Input V),
      (∀ e ∈ td.introEdges, (a.weight e).natAbs ≤ 2^B) →
      ∀ (Q D : Finset (Sym2 V)) (k : Option ℕ),
      let E := td.introEdges
      let m := E.card
      let n := Nat.log 2 m+1+B
      let xs := Allocation.namedInput B td a Q D
      let produced := (Handoff.named t B td a Q D).1.previous.result
      let ask := fun v : Question m => receive t B td.nodeCount (Fintype.card V) m
        xs (marks B) (sizeBits m k) (request v)
      let entry := fun v : Question m => Machine.build t B td.nodeCount (Fintype.card V)
        xs (marks B) (sizeBits m k) (request v)
      ∃ y : Cell n m,
        (∀ v, (ask v).receipt.answer.cell = record (cellLayout n m) y ∧
          within (ask v) (ask v).receipt.answer.paid ∧
          Room.sessionLimit n produced.guard produced.program.value ≤ (ask v).receipt.answer.paid ∧
          (produced.program.value.steps+2)*((m+1)*Room.sessionLimit n produced.guard
            produced.program.value) ≤ (ask v).receipt.answer.paid^2 ∧
          ∃ j, Trace (entry v) j ((ask v).receipt.transfer+(ask v).total) (ask v) ∧
            Room.throughout n produced.program.value.steps (entry v) ∧
            Sieve.events (entry v) = Sieve.plan n produced.guard produced.program.value ∧
            Sieve.Charged (entry v) j ((ask v).receipt.transfer+(ask v).total+
              Sieve.session n produced.guard produced.program.value) (ask v) ∧
            Sieve.run (entry v) 0 0 = (.halt (ask v),j,(ask v).receipt.transfer+
              (ask v).total+Sieve.session n produced.guard produced.program.value) ∧
            interpret (entry v) 0 0 = (.halt (ask v),j,(ask v).receipt.transfer+(ask v).total) ∧
            tableSweep degree t B td a Q D ∧
            (∀ f c i h l,
              Spool.Direct.observe t B td.nodeCount (Fintype.card V) m xs f c i h l ≤
                ceiling degree t (xs.length+B+2)+f.length) ∧
            scheduledWork t B td a Q D ≤ earlier t B td a Q D (sizeBits m k) v +
                admissionWork t B td a Q D ∧
            (∀ f,
              let z := Spool.Direct.run t B td.nodeCount (Fintype.card V) m
                (Spool.Direct.prefixed t xs f)
              z.1 = produced ∧ z.1.work + z.2 ≤ earlier t B td a Q D (sizeBits m k) v +
                directCharge t B td a Q D) ∧
            (ask v).charge (earlier t B td a Q D (sizeBits m k) v)+j+
                compatibilityWork t B td a Q D + directCharge t B td a Q D ≤
              ceiling degree t (xs.length+B+2) ∧
            (∀ f,
              let r := through t B td.nodeCount (Fintype.card V) m
                (Spool.Direct.prefixed t xs f) (marks B) (sizeBits m k) (request v)
              r.1 = .halt (ask v) ∧ r.2.1 = j ∧
                r.2.2+j ≤ ceiling degree t (xs.length+B+2)) ∧
            (∀ f, ∃ w, controlled t B td.nodeCount (Fintype.card V) m
                (Spool.Direct.prefixed t xs f) (marks B) (sizeBits m k) (request v) =
                  some (.halt (ask v),j+2*td.nodeCount,w) ∧
              preparedWalk t B td.nodeCount (Fintype.card V) m (Spool.Direct.prefixed t xs f)
                (Spool.Direct.Setup.word (Fintype.card V)) (marks B) (sizeBits m k) (request v) =
                  some (.halt (ask v),j+2*td.nodeCount,w+Spool.Direct.Setup.extra t td.nodeCount
                    (Fintype.card V) xs) ∧
              w+Spool.Direct.Setup.extra t td.nodeCount (Fintype.card V) xs+
                (j+2*td.nodeCount) ≤ ceiling degree t (xs.length+B+2)) ∧
            HeaderRun degree t B td.nodeCount (Fintype.card V) m (Allocation.overheadCost t td)
              xs (sizeBits m k) v (ask v) j ∧
            StreamRun degree t B td a Q D (sizeBits m k) v (ask v) j ∧
            BankRun degree t B td a Q D (sizeBits m k) v (ask v) j ∧
            TagRun degree t B td a Q D (sizeBits m k) v (ask v) j ∧
            (∀ f g, Spool.Direct.Front.checked t td.nodeCount (Fintype.card V) xs f g) ∧
            (∀ f g, ∃ w, frontWalk t B td.nodeCount (Fintype.card V) m xs f g
                (marks B) (sizeBits m k) (request v) = some (.halt (ask v),j+2*td.nodeCount,w) ∧
              w+(j+2*td.nodeCount) ≤ ceiling degree t (xs.length+B+2)) ∧
            (∀ f, Spool.Direct.Control.Fine.agrees t B td.nodeCount (Fintype.card V) m
              (Spool.Direct.prefixed t xs f)) ∧
            (∀ f g, Spool.Direct.Carry.replay t B td.nodeCount (Fintype.card V) m
              (Spool.Direct.prefixed t xs f) g) ∧
            (let r := Allocation.blank (t+1) (vertexLog V+1)
             Allocation.Stamp.Fits (t+1) (Allocation.overheadCost t td + (t+1)) ⟨[],[]⟩
               (Allocation.Stamp.writeTree (Allocation.named td) r ⟨[],[]⟩).dest) ∧
            (∀ f c i h l u r s, Allocation.overheadCost t td + (t+1) +
              combinedSpace t B td.nodeCount (Fintype.card V) m xs f c i h l u r s ≤
                ceiling degree t (xs.length+B+2)+f.length) ∧
            (∀ (f g : List Bool) (c : Tree (t+1)) (i h l u r s : ℕ) (p : Spool.Direct.Front.Pause),
              Allocation.overheadCost t td + (t+1) +
                combinedSpace t B td.nodeCount (Fintype.card V) m xs (f.drop (t+1)) c i h l u r s +
                Spool.Direct.Front.sample t td.nodeCount (Fintype.card V) xs f g p ≤
                ceiling degree t (xs.length+B+2)+4*f.length+g.length)) ∧
        (y.live = false ↔ ∀ u, ¬ (uniqueAt G a u).Nonempty) ∧
        (y.live = true →
          let u := score n y.data.objective
          (uniqueAt G a u).Nonempty ∧ (∀ w, (uniqueAt G a w).Nonempty → w ≤ u) ∧
          (∀ i : Fin (m+1), number (m+1) (fieldBits m y.data.residue i) =
            ((uniqueAt G a u).filter (fun M => M.card = i.val)).card) ∧
          ∃ z : Maps m, (∀ v, (ask v).receipt.answer.value = some (project z v)) ∧
            (Q ⊆ E → D ⊆ E →
              InverseOn (numbering E) z.project (fiber (bySize (uniqueAt G a u) k) Q D))) := by
  obtain ⟨degree,bound⟩ := uniform_decision
  obtain ⟨space,limit⟩ := Forest.CodeGen.Roster.Resident.uniform
  obtain ⟨tapes,fileLimit⟩ := Allocation.Preorder.uniform_files
  let d := max 3 (max (max degree space) tapes)
  refine ⟨d+10,?_⟩
  intro V ord fin t td G valid B a hw Q D k E m n xs produced ask entry
  obtain ⟨y,out,no,yes⟩ := storage_solver valid B a hw Q D k
  let prev := fun v : Question m => Storage.receiveBits t B td.nodeCount (Fintype.card V) m
    xs (marks B) (sizeBits m k) (request v)
  have same (v : Question m) : (ask v).receipt = (prev v).1 :=
    congrArg Account.receipt (receive_eq valid B a Q D (sizeBits m k) v)
  refine ⟨y,fun v => ⟨?_,?_,?_,?_,?_⟩,no,fun live => ?_⟩
  · rw [same]
    exact (out v).1
  · obtain ⟨ans,bill⟩ := receive_spec valid B a Q D (sizeBits m k) v
    change within (ask v) (ask v).receipt.answer.paid
    change (ask v).receipt = _ at ans
    rw [ans]
    exact bill
  · have ans := (receive_spec valid B a Q D (sizeBits m k) v).1
    change (ask v).receipt = _ at ans
    rw [ans]
    exact Room.session_le B n produced.guard produced.program.value
  · have ans := (receive_spec valid B a Q D (sizeBits m k) v).1
    change (ask v).receipt = _ at ans
    rw [ans]
    exact Room.keep_all_le B n produced.guard produced.program.value
  · obtain ⟨j,tr,halt,ticks⟩ := interpret_input t B td.nodeCount (Fintype.card V) m xs
      (marks B) (sizeBits m k) (request v)
    have log : Sieve.events (entry v) = Sieve.plan n produced.guard produced.program.value :=
      Sieve.named_events valid B a Q D (sizeBits m k) (request v)
    have paid := Sieve.charged tr
    unfold entry at log
    rw [log] at paid
    have room : Room.throughout n produced.program.value.steps (entry v) :=
      Room.named valid B a Q D (sizeBits m k) (request v)
    have base : (ask v).charge (earlier t B td a Q D (sizeBits m k) v)+j ≤
        ceiling d t (xs.length+B+2) :=
      ((Nat.add_le_add_left ticks _).trans (bound valid B a Q D (sizeBits m k) v)).trans
        (JobTape.ceiling_mono (j := d) (by unfold d; omega) (by omega))
    have old : earlier t B td a Q D (sizeBits m k) v ≤ ceiling d t (xs.length+B+2) := by
      unfold Account.charge at base
      omega
    have cost : (ask v).charge (earlier t B td a Q D (sizeBits m k) v)+j+
        compatibilityWork t B td a Q D + directCharge t B td a Q D ≤
        ceiling (d+10) t (xs.length+B+2) :=
      include_admission (k := d) (t := t) (R := xs.length+B+2) (z := ask v) (by omega)
        base (compatibility_le valid B a Q D (sizeBits m k) v)
        (direct_le valid B a Q D (sizeBits m k) v)
    have storage : xs.length+Forest.CodeGen.Roster.Resident.reserve (t+1) td.nodeCount 0 ≤
        ceiling d t (xs.length+B+2) :=
      (limit t B td a Q D).trans
        (JobTape.ceiling_mono (j := d) (by unfold d; omega) (by omega))
    have files : Allocation.Preorder.files (t+1) (vertexLog V+1) td.nodeCount ≤
        ceiling d t (xs.length+B+2) :=
      (fileLimit t B td a Q D).trans
        (JobTape.ceiling_mono (j := d) (by unfold d; omega) (by omega))
    have spaceBound := storage.trans
      (JobTape.ceiling_mono (j := d+10) (by omega) (by omega))
    exact ⟨j,tr,room,log,paid,Sieve.exact_run paid,halt,
      tableSweep_spec valid B a Q D spaceBound,
      fun f c i h l => (Spool.Direct.observe_named valid B a Q D f c i h l).trans
        (by rw [add_right_comm]; exact Nat.add_le_add_right spaceBound _),
      scheduled_le t B td a Q D (sizeBits m k) v,
      direct_named valid B a Q D (sizeBits m k) v,
      cost,through_named valid B a Q D (sizeBits m k) v j _ (Sieve.exact_run paid) cost,
      controlled_named valid B a Q D (sizeBits m k) v j d (Sieve.exact_run paid)
        ((Nat.le_add_right _ _).trans storage) base,
      header_named valid B a Q D (sizeBits m k) v j d (d+10) (by omega)
        (Sieve.exact_run paid) storage files base,
      streamed_named valid B a Q D (sizeBits m k) v j d (d+10) (by unfold d; omega) (by omega)
        (Sieve.exact_run paid) storage files base,
      bank_named valid B a Q D (sizeBits m k) v j d (d+10) (by unfold d; omega) (by omega)
        (Sieve.exact_run paid) storage files base,
      tag_named valid B a Q D (sizeBits m k) v j d (d+10) (by unfold d; omega) (by omega)
        (Sieve.exact_run paid) storage files base,
      Spool.Direct.Front.checked_input t td.nodeCount (Fintype.card V) xs,
      front_named valid B a Q D (sizeBits m k) v j d (Sieve.exact_run paid) storage files base,
      Spool.Direct.Control.Fine.agrees_named valid B a Q D,
      fun f g => Spool.Direct.Carry.replay_input t B td.nodeCount (Fintype.card V) m
        (Spool.Direct.prefixed t xs f) g,
      Allocation.Stamp.fits_root valid,
      combined_le valid B a Q D (sizeBits m k) v d old storage,
      front_space valid B a Q D (sizeBits m k) v d old storage files⟩
  · obtain ⟨ok,best,counts,z,seen,inv⟩ := yes live
    refine ⟨ok,best,counts,z,fun v => ?_,inv⟩
    rw [same]
    exact seen v

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.decision_solver
