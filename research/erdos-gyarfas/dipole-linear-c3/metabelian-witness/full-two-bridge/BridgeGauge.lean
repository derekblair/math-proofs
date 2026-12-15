import BridgeOrbit

namespace OrderTwoFullSlits
open OrderTwoRecover OrderTwoSlit

variable {F : Type} (A V : Rev F)

def gaugeRow : Node F → Node F
  | (false,true,x) => L true (A.run x)
  | p => p

private theorem gauge_tags (s r : Bool) (x : F) :
    (gaugeRow A (s,r,x)).1=s ∧ (gaugeRow A (s,r,x)).2.1=r := by
  cases s <;> cases r <;> exact ⟨rfl,rfl⟩

theorem gaugeRow_inj : Function.Injective (gaugeRow A) := by
  intro ⟨s,r,x⟩ ⟨t,q,y⟩ h
  have s0 : s=t := (gauge_tags A s r x).1.symm.trans ((congrArg Prod.fst h).trans (gauge_tags A t q y).1)
  have r0 : r=q := (gauge_tags A s r x).2.symm.trans ((congrArg (fun p : Node F => p.2.1) h).trans (gauge_tags A t q y).2)
  subst t; subst q
  cases s <;> cases r
  · exact h
  · have hi : A.run x=A.run y := congrArg (fun p : Node F => p.2.2) h
    exact congrArg (L true) (A.inj hi)
  · exact h
  · exact h

theorem gauge_edges {p q : Node F}
    (h : EdgeFull A A (V.mul A) p q) :
    EdgeFull A A.inv V (gaugeRow A p) (gaugeRow A q) := by
  induction h with
  | idEdge r x =>
    cases r
    · exact .idEdge _ _
    · change EdgeFull A A.inv V (L true (A.run x)) (R true x)
      have e : EdgeFull A A.inv V (L true (A.run x)) (R true (A.rev (A.run x))) := .marked1 _
      simpa only [A.left x] using e
  | marked0 x => exact .marked0 _
  | marked1 x => exact .idEdge _ _
  | cross0 x => exact .cross0 _
  | crossV x => exact .crossV _
  | inv _ ih => exact .inv ih

theorem gauge_inverse_mark {n : Nat}
    (h : FullCycle A A (V.mul A) n) : FullCycle A A.inv V n :=
  cycle_map (gaugeRow A) (fun e => gaugeRow_inj A e) (gauge_edges A V) h

theorem bridge_return_fixed (B : Rev F) (x : F) (h : V.run x=x) :
    FullCycle A B V 4 := by
  have e : EdgeFull A B V (L true x) (R false x) := by
    have e0 : EdgeFull A B V (L true x) (R false (V.run x)) := .crossV x
    simpa only [h] using e0
  refine ⟨L false x,[R true x,L true x,R false x],rfl,?_,?_⟩
  · simp [Distinct,DistinctFrom,L,R,Prod.mk.injEq]
  · exact .step (.cross0 _) (.step (.inv (.idEdge _ _)) (.step e (.edge (.inv (.idEdge _ _)))))

theorem bridge_return_period_two (B : Rev F) (x : F) (h : V.run x≠x)
    (h2 : V.run (V.run x)=x) : FullCycle A B V 8 := by
  let y := V.run x
  have e : EdgeFull A B V (L true y) (R false x) := by rw [← h2]; exact .crossV _
  refine ⟨L false x,[R true x,L true x,R false y,L false y,R true y,L true y,R false x],rfl,?_,?_⟩
  · simp [Distinct,DistinctFrom,L,R,Prod.mk.injEq,y,h,Ne.symm h]
  · exact .step (.cross0 _) (.step (.inv (.idEdge _ _))
      (.step (.crossV _) (.step (.inv (.idEdge _ _)) (.step (.cross0 _)
      (.step (.inv (.idEdge _ _)) (.step e (.edge (.inv (.idEdge _ _)))))))))

#print axioms gauge_inverse_mark
#print axioms bridge_return_period_two
end OrderTwoFullSlits
