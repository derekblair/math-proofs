import URMForestTables

/-!
The unique-key table gives exactly one probe at the canonical empty
state. This includes the case of a present row of zero mass. Connect
the signed worker to this readout on the actual separator script.
-/
set_option autoImplicit false
namespace URMForestLift.Reduction.Summary.Bits.Program.Ordered
open URMChoice Scores URMBitRun.Graph PacketGraph
attribute [local instance] ForestTrial.eqKey
variable {p w t m n R : ℕ} {A B : Type} [CommRing A] {X : A}
  {es : List (URMBitRun.Graph.Row p w)}

theorem find (f : Model X B R t) (k : State (t+1)) (hk : Good k)
    (xs : Rows (State (t+1)) A) (hs : Safe n xs) (nd : (xs.map Prod.fst).Nodup) :
    Typed.probe (label k) (xs.map (row f.save)) = (eval (probe k) xs).map f.save ∧
      ∀ v, eval (probe k) xs = some v → v.1.natAbs ≤ n := by
  induction xs with
  | nil => exact ⟨rfl,fun _ h => by contradiction⟩
  | cons x xs ih =>
    obtain ⟨j,u⟩ := x
    obtain ⟨hj,hu⟩ := hs _ List.mem_cons_self
    rw [List.map_cons,List.nodup_cons] at nd
    rw [eval_cons,List.map_cons,Typed.probe]
    simp only [row,same hj hk]
    by_cases eq : j = k
    · subst j
      have miss := (history_readout k xs).1.mpr nd.1
      simp only [miss,plus_none]
      exact ⟨rfl,fun v he => (Option.some.inj he) ▸ hu⟩
    · rw [ite_eq_right eq,ite_eq_right eq]
      exact ih hs.tail nd.2

theorem probe_table (f : Model X B R t) (d : Script.Code p w t)
    (le : Bitmap.width (Simple.records d).length w ≤ R) :
    Typed.probe (ForestKey.empty (t+1)) (Typed.solve f.a d) =
        (solve X (program d)).map f.save ∧
    ∀ v, solve X (program d) = some v → (BitVec.ofInt R v.1).toInt = v.1 := by
  obtain ⟨hs,eq⟩ := tables f d le (Nat.le_refl _)
  rw [eq,← root,solve_eval]
  obtain ⟨out,bound⟩ := find f _ (initial_good _) _ hs (table_distinct _)
  exact ⟨out,fun v hv => signed le (bound v hv)⟩

theorem result (X : A) (h : Simple.Promise es) :
    let R := PacketReply.field es
    let out := ForestTrial.output (rules R (width es)) (tree es)
    Bitmap.unpack R out =
      (solve X (instructions (input es) (width es) (td (tree es)))).map Prod.fst := by
  have len := SignedPacket.data h
  rw [← Bitmap.length h] at len
  obtain ⟨out,exactScore⟩ := probe_table (scores X _ _) (tree es) len
  dsimp only
  rw [numbered h]
  unfold ForestTrial.output
  erw [out]
  cases eq : solve X (program (tree es)) with
  | none => erw [eq]; rfl
  | some v =>
    erw [eq]
    change some (Bitmap.trim (PacketReply.field es) (Bitmap.pad (PacketReply.field es)
      (BitVec.ofInt (PacketReply.field es) v.1))).toInt = some v.1
    rw [Bitmap.unpad,exactScore _ eq]

theorem execute (X : A) (h : Simple.Promise es) (tail : URMBitRun.Trial.Word) :
    let R := PacketReply.field es
    let out := ForestTrial.output (rules R (width es)) (tree es)
    let z : FinePacket.State := .emit tail.reverse (Readout.finish [] out)
    let g := ForestTrial.step (rules R)
    Bitmap.unpack R out = (solve X (instructions (input es) (width es) (td (tree es)))).map Prod.fst ∧
    out.length = R+1 ∧ ∃ n, n ≤ FinePacket.time es tail ∧
      URMBitRun.Span g FinePacket.cells (FinePacket.peak es tail)
        (.play ⟨Setup.input es tail,0,0⟩) n z ∧ g z = none :=
  ⟨result X h,ForestTrial.run es tail (rules _)⟩

end URMForestLift.Reduction.Summary.Bits.Program.Ordered

#print axioms URMForestLift.Reduction.Summary.Bits.Program.Ordered.find
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Ordered.probe_table
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Ordered.result
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Ordered.execute
