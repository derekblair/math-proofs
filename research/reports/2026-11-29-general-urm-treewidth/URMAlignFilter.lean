import URMAlignAuto

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Align
open KeyBits
variable {b : ℕ} (u v : State b)

def allow (h d : ℕ) (x : Bool × ℕ) := (x.1,x.2+Offer.keepFee h d)

theorem charged_bill (h d p : ℕ) (test : List Bool → Bool × ℕ) (xs : List Bool) :
    Offer.charged h d (fun bits => bill p (test bits)) xs = bill p (allow h d (test xs)) := by
  simp only [Offer.charged,bill,allow,Nat.add_assoc]

theorem regroup (h a b c : ℕ) (v : Tally (List Bool)) :
    extraWork a (addTraffic h (extraWork b (extraWork c v))) =
      extraWork (a+b+c) (addTraffic h v) := by
  obtain ⟨x,g,t,k⟩ := v
  simp only [extraWork,addTraffic]
  congr 1 <;> omega

theorem insert_eq (hu : Good u) :
    insert b (wordOf u) = extraWork (oneWork u.2.2) (insertInput u.2.2) := by
  let x := (rowField b u.1 u.2.1).bits u.2.2
  let q := u.2.1+1
  have h := Roster.pump u.2.2.1 (insertion u.2.1) (Introduce.cells u.2.2)
    (insertTest u.2.2) (insertTest_iff u.2.2) (insert_room u.2.2)
    (fun z => allow (b+q) (slotDepth b b q) (one b u.1 u.2.1 (List.ofFn x) (Offer.flat z)))
    (insertPrice b u.1 u.2.1)
    (singleFee b u.1 u.2.1+(unaryFee b u.1 u.2.1+Offer.keepFee (b+q) (slotDepth b b q)))
    (insertTest_gates u.2.2) (fun z => by
      simp only [allow,one_eq b u.1 u.2.1 x z,insertTest,Nat.add_assoc] <;> rfl)
  have same : one b 0 u.2.1 = one b u.1 u.2.1 := by
    funext xs bits
    simp only [one,field_zero u hu]
  have paid : insertPrice b 0 u.2.1 = insertPrice b u.1 u.2.1 := by
    rw [insertPrice,insertPrice,field_zero u hu]
  simp only [insert,mask u]
  simp only [dimensions u hu,width_zero u hu,same,paid]
  rw [insertInput_eq u.2.2 (insert_room u.2.2)]
  unfold x q at h
  simp only [wordOf,Emit.payload,charged_bill,h]
  simp only [oneWork,oneSetup,regroup,insertTest] <;> rfl

theorem join_eq (hu : Good u) (hv : Good v) :
    join b (pairOf u v) = extraWork (twoWork u.2.2 v.2.2) (joinInput u.2.2 v.2.2) := by
  let x := (rowField b u.1 u.2.1).bits u.2.2
  let y := (rowField b v.1 v.2.1).bits v.2.2
  let ok := (Emit.report (Emit.run (Emit.entry (Emit.Feed.rowPins u) (Emit.Feed.rowPins v)))).ok
  let q := u.2.1+v.2.1
  have h := Roster.pump u.2.2.1 finSumFinEquiv.symm (RowJoin.orders u.2.2 v.2.2)
    (joinTest u.2.2 v.2.2) (joinTest_iff u.2.2 v.2.2) (join_room u.2.2 v.2.1)
    (fun z => allow (b+q) (slotDepth b b q)
      (two b u.1 v.1 u.2.1 v.2.1 ok (List.ofFn x) (List.ofFn y) (Offer.flat z)))
    (CodeGen.joinPrice b u.1 v.1 u.2.1 v.2.1)
    (jointFee b u.1 v.1 u.2.1 v.2.1+
      (pairFee b u.1 v.1 u.2.1 v.2.1+Offer.keepFee (b+q) (slotDepth b b q)))
    (joinTest_gates u.2.2 v.2.2) (fun z => by
      have eq := two_eq b u.1 v.1 u.2.1 v.2.1 x y z
      change two b u.1 v.1 u.2.1 v.2.1 ok (List.ofFn x) (List.ofFn y) (Offer.flat z) = _ at eq
      simp only [allow,eq,joinTest,Nat.add_assoc] <;> rfl)
  have same : two b 0 0 u.2.1 v.2.1 = two b u.1 v.1 u.2.1 v.2.1 := by
    funext cached xs ys bits
    simp only [two,field_zero u hu,field_zero v hv]
  have paid : CodeGen.joinPrice b 0 0 u.2.1 v.2.1 = CodeGen.joinPrice b u.1 v.1 u.2.1 v.2.1 := by
    simp only [CodeGen.joinPrice,field_zero u hu,field_zero v hv]
  simp only [join,pairOf,mask u]
  simp only [dimensions u hu,dimensions v hv,same,paid,(Emit.Feed.child_reply u v).1]
  rw [joinInput_eq u.2.2 v.2.2 (join_room u.2.2 v.2.1)]
  unfold x y ok q at h
  simp only [wordOf,Emit.payload,charged_bill,h]
  simp only [twoWork,twoSetup,regroup,jointWidth,width_zero u hu,width_zero v hv,
    joinTest,joinVisits] <;> rfl

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Align
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Align.insert_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Align.join_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Align.regroup
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Align.charged_bill
