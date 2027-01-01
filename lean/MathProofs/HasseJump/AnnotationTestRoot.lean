import MathProofs.HasseJump.AnnotationTestLists

/-! # Tests on two, three and four levels of list witnesses

The acceptance bit only inspects marking and slot coordinates. Relabelling
may identify colours and may identify records at any of the four levels.
-/

namespace HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire

variable {K I : Type}

namespace Tests

def degreeTest (s : More (More BaseData) K) (p q : K → Bool) :=
  atPoints s fun t =>
    let edge := hits t.1.2.2.2
    let x := fun i : K × Bool => p i.1
    let y := fun i : K × Bool => q i.1
    let same := meets t.1 y Prod.snd
    implies (edge x y) (implies (edge x Prod.snd) same) &&
      implies (edge y x) (implies (edge Prod.snd x) same)

def coverTest (s : More (More BaseData) K) (p q : K → Bool) :=
  prior (project s) p q && atPoints s fun t =>
    implies (prior t (p ∘ Prod.fst) Prod.snd) (!(prior t Prod.snd (q ∘ Prod.fst)))

def pairTest (s : More (More BaseData) K) (p q : K → Bool) :=
  let arc := hits s.1.2.2.1 p q
  let sel := hits s.1.2.2.2 p q
  let cov := coverTest s p q
  let back := fun b => reachesTest (project s) b q p
  implies arc (!(back false)) &&
    (implies sel cov && (degreeTest s p q && implies cov (implies (!sel) (!(back true)))))

def rootTest (s : StoreData K) :=
  atPoints (G := More (More BaseData)) s fun t =>
    atPoints (G := More BaseData) t fun u => pairTest u (fun i => i.1.2) Prod.snd

def closedTest (s : StoreData (Ports K)) :=
  !(s.1.1.any (slot false)) && !(s.1.1.any (slot true))

variable [DecidableEq I]

theorem degreeTest_eq (e : K → I) (s : More (More BaseData) K) (p q : I → Bool) :
    degreeTest s (p ∘ e) (q ∘ e) = degreeBit (readTwo e s) p q := by
  unfold degreeTest degreeBit
  refine atPoints_eq (G := BaseData) (F := Raw) e (readOne (marked e)) s (fun _ => rfl) ?_
  intro t
  let x := fun i : I × Bool => p i.1
  let y := fun i : I × Bool => q i.1
  have a := Bool.eq_iff_iff.mp (hits_eq (marked e) t.1.2.2.2 x y)
  have b := Bool.eq_iff_iff.mp (hits_eq (marked e) t.1.2.2.2 x Prod.snd)
  have c := Bool.eq_iff_iff.mp (hits_eq (marked e) t.1.2.2.2 y x)
  have d := Bool.eq_iff_iff.mp (hits_eq (marked e) t.1.2.2.2 Prod.snd x)
  have same := Bool.eq_iff_iff.mp (meets_eq (marked e) t.1 y Prod.snd)
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,implies_iff,decide_eq_true_eq]
  exact and_congr ⟨fun f h l => same.mp (f (a.mpr h) (b.mpr l)),
      fun f h l => same.mpr (f (a.mp h) (b.mp l))⟩
    ⟨fun f h l => same.mp (f (c.mpr h) (d.mpr l)),
      fun f h l => same.mpr (f (c.mp h) (d.mp l))⟩

theorem coverTest_eq (e : K → I) (s : More (More BaseData) K) (p q : I → Bool) :
    coverTest s (p ∘ e) (q ∘ e) = coverBit (readTwo e s) p q := by
  rw [coverTest,coverBit,prior_eq e,project_eq]
  refine congrArg (fun z => beforeBit (cut (readTwo e s)) p q && z) ?_
  refine atPoints_eq (G := BaseData) (F := Raw) e (readOne (marked e)) s (fun _ => rfl) ?_
  intro t
  have a := Bool.eq_iff_iff.mp (prior_eq (marked e) t (p ∘ Prod.fst) Prod.snd)
  have b := Bool.eq_iff_iff.mp (prior_eq (marked e) t Prod.snd (q ∘ Prod.fst))
  apply Bool.eq_iff_iff.mpr
  rw [implies_iff,Bool.not_eq_true',Bool.eq_false_iff,decide_eq_true_eq]
  exact ⟨fun f h l => f (a.mpr h) (b.mpr l),fun f h l => f (a.mp h) (b.mp l)⟩

theorem pairTest_eq (e : K → I) (s : More (More BaseData) K) (p q : I → Bool) :
    pairTest s (p ∘ e) (q ∘ e) = pairBit (readTwo e s) p q := by
  apply Bool.eq_iff_iff.mpr
  simp only [pairTest,Bool.and_eq_true,implies_iff,Bool.not_eq_true',Bool.eq_false_iff,
    hits_eq e,coverTest_eq e,degreeTest_eq e,reachesTest_eq e,project_eq,pairBit,decide_eq_true_eq] <;> rfl

theorem rootTest_eq (e : K → I) (s : StoreData K) :
    rootTest s = acceptBit (storeRead e s) := by
  letI := ground.lift.eq (((I × Bool) × Bool) × Bool)
  letI := ground.lift.lift.eq ((I × Bool) × Bool)
  unfold rootTest acceptBit
  refine atPoints_eq (G := More (More BaseData)) (F := Next (Next Raw))
    e (readThree (marked e)) s (fun _ => rfl) ?_
  intro t
  refine atPoints_eq (G := More BaseData) (F := Next Raw)
    (marked e) (readTwo (marked (marked e))) t (fun _ => rfl) ?_
  intro u
  exact pairTest_eq (marked (marked e)) u (fun i => i.1.2) Prod.snd

theorem closedTest_eq (e : K → I) (s : StoreData (Ports K)) :
    closedTest s = shut (storeRead (portMap e) s) := by
  have eq (b : Bool) : s.1.1.any (slot b) =
      occupied (storeRead (portMap e) s).1 (slot b) :=
    any_eq (portMap e) s.1 (slot b)
  apply Bool.eq_iff_iff.mpr
  simp only [closedTest,Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff,eq,
    shut,decide_eq_true_eq]
  exact ⟨fun h b => by cases b; exact h.1; exact h.2,fun h => ⟨h false,h true⟩⟩

end Tests

def finalTest (s : StoreData (Ports K)) := Tests.closedTest s && Tests.rootTest s

theorem finalTest_eq [DecidableEq I] (e : K → I) (s : StoreData (Ports K)) :
    finalTest s =
      (shut (storeRead (portMap e) s) && acceptBit (storeRead (portMap e) s)) := by
  rw [finalTest,Tests.closedTest_eq e,Tests.rootTest_eq (portMap e)]

end HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire
