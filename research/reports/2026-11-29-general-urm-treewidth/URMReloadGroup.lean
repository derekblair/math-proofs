import URMReloadStart

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Reload
open Stream.Returns (Head)
open KeyBits (rowWidth)
open Sequential.Serial (duplicate_eq)
open Sequential.Serial.Ribbon.Raw.Storage (portCopy_eq)

theorem kept (b w : ℕ) (xs : List Bool) :
    (Align.measure b w xs).kept = xs := by
  simp only [Align.measure,portCopy_eq,duplicate_eq]

/-- Pass the actual state returned by measurement to the first
proposal and export the restored child along with the filter tally. -/
def insert (b : ℕ) (x : Head) :=
  let c := sample b (depth b) (seed x)
  let m := c.2.count
  let z := prime b (depth b) x.live c.2 (sample_eq b (depth b) (seed x)) (insertion m) (unary b m) c.1
  (z.1,extraWork c.2.work (addTraffic (rowWidth b 0 m + rowWidth b 0 m) z.2))

def join (b : ℕ) (args : Bool × Head × Head) :=
  let c := sample b (depth b) (seed args.2.1)
  let u := sample b (depth b) (seed args.2.2)
  let m := c.2.count
  let j := u.2.count
  let f : Fin (m+j) ≃ (Fin m ⊕ Fin j) := finSumFinEquiv.symm
  let z := prime b (depth b) args.2.1.live c.2 (sample_eq b (depth b) (seed args.2.1)) f
    (binary b m j args.1) (c.1,u.1)
  (z.1,extraWork (c.2.work+u.2.work)
    (addTraffic (jointWidth b 0 0 m j + jointWidth b 0 0 m j) z.2))

theorem insert_eq (b : ℕ) (x : Head) :
    (insert b x).2 = Align.insert b x := by
  let c := sample b (depth b) (seed x)
  let m := c.2.count
  have eq := prime_eq b (depth b) x.live c.2 (sample_eq b (depth b) (seed x)) (insertion m) (unary b m)
    (fun bits => bill (insertPrice b 0 m) (Align.one b 0 m x.live bits))
    (unary_eq b m) c.1
  unfold m c at eq
  simp only [insert,eq]
  simp only [Align.insert,Align.prime,Align.launch_eq,sample_eq,kept]

theorem join_eq (b : ℕ) (args : Bool × Head × Head) :
    (join b args).2 = Align.join b args := by
  let c := sample b (depth b) (seed args.2.1)
  let u := sample b (depth b) (seed args.2.2)
  let m := c.2.count
  let j := u.2.count
  let f : Fin (m+j) ≃ (Fin m ⊕ Fin j) := finSumFinEquiv.symm
  have eq := prime_eq b (depth b) args.2.1.live c.2 (sample_eq b (depth b) (seed args.2.1)) f
    (binary b m j args.1)
    (fun bits => bill (CodeGen.joinPrice b 0 0 m j)
      (Align.two b 0 0 m j args.1 args.2.1.live args.2.2.live bits))
    (binary_eq b m j args.1) (c.1,u.1)
  unfold f m j c u at eq
  simp only [join,eq]
  simp only [Align.join,Align.prime,Align.launch_eq,sample_eq,kept]

theorem returned (b : ℕ) (x y : Head) (ok : Bool) :
    (insert b x).1.word = x ∧ (join b (ok,x,y)).1.1.word = x ∧ (join b (ok,x,y)).1.2.word = y :=
  ⟨(insert b x).1.restored,(join b (ok,x,y)).1.1.restored,(join b (ok,x,y)).1.2.restored⟩

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Reload
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Reload.kept
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Reload.insert_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Reload.join_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Reload.returned
