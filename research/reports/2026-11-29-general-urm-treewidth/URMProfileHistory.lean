import URMProfileMerge
import URMInsertRanks

namespace URMForestLift.Reduction.Summary.Bits.Program
open URMChoice URMSignedRank.Fiber
variable {b : ℕ} {R : Type} [CommRing R]

/-- An unaggregated branch history with its entire list of level
profiles. No sign is stored, either at a branch or in a profile. -/
structure Bundle (b : ℕ) where
  state : State b
  weight : ℤ
  degree : ℕ
  levels : Family

namespace Bundle

def Sound (p : Bundle b) :=
  Valid (pinCount p.state.2.2) p.levels ∧ ∃ h : ℕ, totalSign p.levels = (-1 : ℤ)^h

def read (X : R) (p : Bundle b) : State b × Value R :=
  (p.state,p.weight,(totalSign p.levels : R) * (-X)^p.degree)

def Tracks (X : R) (xs : List (Bundle b)) (ys : Rows (State b) R) :=
  (∀ p ∈ xs, p.Sound) ∧ xs.map (read X) = ys

variable (X : R)

theorem nil : Tracks X ([] : List (Bundle b)) [] := ⟨by simp,rfl⟩

theorem cons {p : Bundle b} {q : State b × Value R}
    {xs : List (Bundle b)} {ys : Rows (State b) R} (ok : p.Sound) (eq : read X p = q)
    (tail : Tracks X xs ys) : Tracks X (p::xs) (q::ys) := by
  refine ⟨?_,by rw [List.map_cons,eq,tail.2]⟩
  intro y hy
  rcases List.mem_cons.mp hy with rfl|h
  · exact ok
  · exact tail.1 y h

theorem append {xs xs' : List (Bundle b)} {ys ys'} (l : Tracks X xs ys) (r : Tracks X xs' ys') :
    Tracks X (xs ++ xs') (ys ++ ys') :=
  ⟨fun p hp => (List.mem_append.mp hp).elim (l.1 p) (r.1 p),
    by rw [List.map_append,l.2,r.2]⟩

theorem flatten {xs : List (Bundle b)} {ys} (h : Tracks X xs ys)
    (f : Bundle b → List (Bundle b)) (g : State b × Value R → Rows (State b) R)
    (step : ∀ p, p.Sound → Tracks X (f p) (g (read X p))) :
    Tracks X (xs.flatMap f) (ys.flatMap g) := by
  rw [← h.2]
  have good := h.1
  clear h
  induction xs with
  | nil => exact nil X
  | cons p xs ih =>
    rw [List.map_cons,List.flatMap_cons,List.flatMap_cons]
    exact append X (step p (good p (by simp)))
      (ih fun i hi => good i (List.mem_cons_of_mem _ hi))

/-- The unique leaf profile has no levels, including when b is positive. -/
def start (b : ℕ) : Bundle b := ⟨key (initial b),0,0,[[]]⟩

theorem start_spec (b : ℕ) :
    Tracks X [start b] [(key (initial b),0,1)] := by
  refine cons X ?_ ?_ (nil X)
  · change Valid (pinCount (canonical (initial b))) [[]] ∧ _
    rw [initial_count]
    exact ⟨by simp [Valid,pins],0,by simp [start,totalSign,URMSignedRank.Fiber.sign,free]⟩
  · simp [read,start,totalSign,URMSignedRank.Fiber.sign,free]

/-- The common unary projection for edge and forget. The degree
increment is one exactly for selection. -/
def shrink (p : Bundle b) (K : Finset ℕ) (delta : ℤ) (d : ℕ) (z : Output.Entry b) :
    Bundle b :=
  ⟨key z.2.2.1,p.weight + delta,p.degree + d,trim (liveRanks p.state.2.2) K p.levels⟩

theorem shrink_spec (p : Bundle b) (ok : p.Sound) (K : Finset ℕ) (delta : ℤ) (d : ℕ)
    (z : Output.Entry b) (proj : Output.Projection z (liveRanks p.state.2.2) K) :
    (shrink p K delta d z).Sound ∧
    read X (shrink p K delta d z) =
      ((finish delta ((-X)^d) z).1,times (read X p).2 (finish delta ((-X)^d) z).2) := by
  obtain ⟨fit,eq⟩ := trim_spec _ _ proj.subset p.levels (by rw [liveRanks_card]; exact ok.1)
  rw [← proj.sign] at eq
  constructor
  · obtain ⟨h,unit⟩ := ok.2
    refine ⟨?_,h + ((liveRanks p.state.2.2).card - K.card),?_⟩
    · change Valid (pinCount (canonical z.2.2.1)) _
      rw [proj.count]
      exact fit
    · simp only [shrink,eq,unit,proj.sign,pow_add]
  · simp only [read,shrink,finish,times,eq,Int.cast_mul,pow_add]
    refine Prod.ext rfl (Prod.ext rfl ?_)
    ring

theorem option_spec (p : Bundle b) (ok : p.Sound) (K : Finset ℕ) (delta : ℤ) (d : ℕ)
    (o : Option (Output.Entry b))
    (proj : ∀ z, o = some z → Output.Projection z (liveRanks p.state.2.2) K) :
    Tracks X (o.toList.map (shrink p K delta d))
      (URMChoice.extend (read X p).2 (o.toList.map (finish delta ((-X)^d)))) := by
  cases o with
  | none => exact nil X
  | some z =>
    obtain ⟨good,eq⟩ := shrink_spec X p ok K delta d z (proj z rfl)
    exact cons X good eq (nil X)

def drop (x : Fin b) (p : Bundle b) :=
  (Forget.branch p.state.2.2 x).toList.map (shrink p (Forget.remaining p.state.2.2 x) 0 0)

theorem drop_spec (x : Fin b) (p : Bundle b) (ok : p.Sound) :
    Tracks X (drop x p) (URMChoice.extend (read X p).2 (forget x p.state)) := by
  simpa only [pow_zero,drop,forget] using
    option_spec X p ok (Forget.remaining p.state.2.2 x) 0 0 (Forget.branch p.state.2.2 x)
      (fun _ hz => Forget.projection _ _ hz)

def offer (x y : Fin b) (take : Bool) (delta : ℤ) (d : ℕ) (p : Bundle b) :=
  (Edge.branch p.state.2.2 x y take).toList.map
    (shrink p (Edge.remaining p.state.2.2 x y take) delta d)

def insertEdge (x y : Fin b) (req allow : Bool) (w : ℤ) (p : Bundle b) :=
  (if req then [] else offer x y false 0 0 p) ++
    (if allow then offer x y true w 1 p else [])

theorem insertEdge_spec (x y : Fin b) (req allow : Bool) (w : ℤ) (p : Bundle b) (ok : p.Sound) :
    Tracks X (insertEdge x y req allow w p) (URMChoice.extend (read X p).2 (edge X x y req allow w p.state)) := by
  simp only [insertEdge,edge,URMChoice.extend,List.map_append]
  apply append X
  · cases req with
    | true => exact nil X
    | false =>
      simpa only [Bool.false_eq_true,if_false,pow_zero,offer,URMChoice.extend] using
        option_spec X p ok (Edge.remaining p.state.2.2 x y false) 0 0
          (Edge.branch p.state.2.2 x y false) (fun _ hz => Edge.projection _ _ _ _ hz)
  · cases allow with
    | true =>
      simpa only [if_true,pow_one,offer,URMChoice.extend] using
        option_spec X p ok (Edge.remaining p.state.2.2 x y true) w 1
          (Edge.branch p.state.2.2 x y true) (fun _ hz => Edge.projection _ _ _ _ hz)
    | false => exact nil X

end Bundle
end URMForestLift.Reduction.Summary.Bits.Program
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Bundle.nil
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Bundle.cons
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Bundle.append
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Bundle.flatten
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Bundle.start_spec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Bundle.shrink_spec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Bundle.option_spec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Bundle.drop_spec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Bundle.insertEdge_spec
