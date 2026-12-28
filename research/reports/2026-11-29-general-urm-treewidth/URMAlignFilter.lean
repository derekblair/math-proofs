import URMAlignAuto

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Align
open KeyBits
variable {b : ℕ} (u v : State b)

theorem regroup (h a b c : ℕ) (v : Tally (List Bool)) :
    extraWork a (addTraffic h (extraWork b (extraWork c v))) =
      extraWork (a+b+c) (addTraffic h v) := by
  obtain ⟨x,g,t,k⟩ := v
  simp only [extraWork,addTraffic]
  congr 1 <;> omega

theorem insert_eq (hu : Good u) :
    insert b (wordOf u) = extraWork (oneWork u.2.2) (insertInput u.2.2) := by
  let x := (rowField b u.1 u.2.1).bits u.2.2
  have h := Roster.pump u.2.2.1 (insertion u.2.1) (Introduce.cells u.2.2)
    (insertTest u.2.2) (insertTest_iff u.2.2) (insert_room u.2.2)
    (fun z => one b u.1 u.2.1 (List.ofFn x) (Offer.flat z))
    (insertPrice b u.1 u.2.1) (singleFee b u.1 u.2.1+unaryFee b u.1 u.2.1)
    (insertTest_gates u.2.2) (one_eq b u.1 u.2.1 x)
  have same : one b 0 u.2.1 = one b u.1 u.2.1 := by
    funext xs bits
    simp only [one,field_zero u hu]
  have paid : insertPrice b 0 u.2.1 = insertPrice b u.1 u.2.1 := by
    rw [insertPrice,insertPrice,field_zero u hu]
  simp only [insert,mask u]
  simp only [dimensions u hu,width_zero u hu,same,paid]
  rw [insertInput_eq u.2.2 (insert_room u.2.2)]
  unfold x at h
  simp only [wordOf,Emit.payload,h]
  simp only [oneWork,oneSetup,regroup,insertTest] <;> rfl

theorem join_eq (hu : Good u) (hv : Good v) :
    join b (pairOf u v) = extraWork (twoWork u.2.2 v.2.2) (joinInput u.2.2 v.2.2) := by
  let x := (rowField b u.1 u.2.1).bits u.2.2
  let y := (rowField b v.1 v.2.1).bits v.2.2
  let ok := (Emit.report (Emit.run (Emit.entry (Emit.Feed.rowPins u) (Emit.Feed.rowPins v)))).ok
  have h := Roster.pump u.2.2.1 finSumFinEquiv.symm (RowJoin.orders u.2.2 v.2.2)
    (joinTest u.2.2 v.2.2) (joinTest_iff u.2.2 v.2.2) (join_room u.2.2 v.2.1)
    (fun z => two b u.1 v.1 u.2.1 v.2.1 ok (List.ofFn x) (List.ofFn y) (Offer.flat z))
    (CodeGen.joinPrice b u.1 v.1 u.2.1 v.2.1)
    (jointFee b u.1 v.1 u.2.1 v.2.1+pairFee b u.1 v.1 u.2.1 v.2.1)
    (joinTest_gates u.2.2 v.2.2) (two_eq b u.1 v.1 u.2.1 v.2.1 x y)
  have same : two b 0 0 u.2.1 v.2.1 = two b u.1 v.1 u.2.1 v.2.1 := by
    funext cached xs ys bits
    simp only [two,field_zero u hu,field_zero v hv]
  have paid : CodeGen.joinPrice b 0 0 u.2.1 v.2.1 = CodeGen.joinPrice b u.1 v.1 u.2.1 v.2.1 := by
    simp only [CodeGen.joinPrice,field_zero u hu,field_zero v hv]
  simp only [join,pairOf,mask u]
  simp only [dimensions u hu,dimensions v hv,same,paid,(Emit.Feed.child_reply u v).1]
  rw [joinInput_eq u.2.2 v.2.2 (join_room u.2.2 v.2.1)]
  unfold x y ok at h
  simp only [wordOf,Emit.payload,h]
  simp only [twoWork,twoSetup,regroup,jointWidth,width_zero u hu,width_zero v hv,
    joinTest,joinVisits] <;> rfl

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Align
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Align.insert_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Align.join_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Align.regroup
