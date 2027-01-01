import HasseStrictWidth
import HasseAffineControl

/-! The paired label comparison is deliberately partial. It skips
some calls entirely. Show that it is complete on the width builder,
including the two embeddings of its local labels into the controller. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.WidthPackets
open HasseVertexCoverFPT Replay.Batch
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

private def recognizes {A : Type} (cmp : MatchPC A) : Prop :=
  ∀ x, cmp.same x x = true

private theorem join_recognizes {A B : Type} {p : MatchPC A} {q : MatchPC B}
    (hp : recognizes p) (hq : recognizes q) : recognizes (MatchPC.join p q) := by
  rintro (x | y)
  · exact hp x
  · exact hq y

private theorem unit_recognizes : recognizes (MatchPC.known Unit) := by
  rintro ⟨⟩
  rfl

private def noCalls {K : Type} : Flow K → Bool
  | .nop => true
  | .step _ => true
  | .seq p q => noCalls p && noCalls q
  | .test _ p q => noCalls p && noCalls q
  | .loop _ p => noCalls p
  | @Flow.call _ _S _E _ _ _ _ _ => false

private theorem basic_recognizes {K : Type} (p : Flow K) (h : noCalls p = true) :
    recognizes (MatchPC.basic p) := by
  induction p with
  | nop => exact fun x => Empty.elim (show Empty from x)
  | step => exact unit_recognizes
  | seq p q ih jh =>
    rw [noCalls,Bool.and_eq_true] at h
    exact join_recognizes (ih h.1) (jh h.2)
  | test _ p q ih jh =>
    rw [noCalls,Bool.and_eq_true] at h
    exact join_recognizes unit_recognizes (join_recognizes (ih h.1) (jh h.2))
  | loop _ p ih => exact join_recognizes unit_recognizes (ih h)
  | call => simp [noCalls] at h

private theorem placed_same {K L : Type} {P : Program K L} {p : Flow K}
    (site : Site P p) (cmp : MatchPC p.Lbl) (a b : p.Lbl) :
    (MatchPC.inside site cmp).same (site.addr a) (site.addr b) = cmp.same a b := by
  simp only [MatchPC.inside,(site.read_eq (site.addr a) a).mpr rfl,
    (site.read_eq (site.addr b) b).mpr rfl]

private def localAddr (x : finishWidth.Lbl) : pairedInterpolation.Lbl :=
  .inr (.inl (.inl (.inr (.inl (.inr x)))))

theorem width_match (x y : finishWidth.Lbl) :
    pairedMatch.same (widthLabel pairedSite x) (widthLabel pairedSite y) = true ↔ x = y := by
  have placed (cmp : MatchPC pairedInterpolation.Lbl) :
      (MatchPC.inside pairedSite cmp).same (widthLabel pairedSite x) (widthLabel pairedSite y) =
        cmp.same (localAddr x) (localAddr y) :=
    placed_same pairedSite cmp (localAddr x) (localAddr y)
  have reduce : pairedMatch.same (widthLabel pairedSite x) (widthLabel pairedSite y) =
      (MatchPC.basic finishWidth).same x y := by
    rewrite (config := { transparency := .default }) [pairedMatch,placed]
    rfl
  have reflects {A : Type} (cmp : MatchPC A) (ok : recognizes cmp) (i j : A) :
      cmp.same i j = true ↔ i = j :=
    ⟨fun h => cmp.sound h,by rintro rfl; exact ok i⟩
  rewrite [reduce]
  exact reflects _ (basic_recognizes finishWidth (by decide +kernel)) x y

private theorem label_at {I : Input} (h : (Exec.core I).length = 0)
    {j : ℕ} (lt : j < finishCost 66283 I.n) {x : PairedShot}
    (hit : CompiledAt I (widthBoundary I.n+j) x) :
    x.label = (widthPoint I j).1 := by
  have edge := Option.some.inj (hit.1.symm.trans (width_edge I h j lt).1)
  have same : some x.label = some (widthPoint I j).1 :=
    congrArg (fun e : Replay.Edge Bus (Label pairedBody.Lbl) => e.1.l) edge
  exact Option.some.inj same

/-- The label guard on any two compiled steps agrees with the local
return test. Neither step needs to lie at a packet boundary. -/
theorem width_return {I : Input} (h : (Exec.core I).length = 0)
    {i j : ℕ} (hi : i < finishCost 66283 I.n) (hj : j < finishCost 66283 I.n)
    {x y : PairedShot} (a : CompiledAt I (widthBoundary I.n+i) x)
    (b : CompiledAt I (widthBoundary I.n+j) y) :
    let route := widthRoute 66283 I.n (widthRest I)
    Replay.Batch.back pairedMatch x.label (some y.label) = true ↔ (route.point j).1 = (route.point i).1 := by
  intro route
  have compare {A : Type} (cmp : MatchPC A) {a b c d : A} (p : a = c) (q : b = d) :
      Replay.Batch.back cmp a (some b) = true ↔ cmp.same d c = true := by
    subst c d
    rfl
  have left : x.label = widthLabel pairedSite (route.point i).1 := label_at h hi a
  have right : y.label = widthLabel pairedSite (route.point j).1 := label_at h hj b
  exact (compare pairedMatch left right).trans (width_match (route.point j).1 (route.point i).1)

/-- Start at the header. The strict index provides both labels, with
no assumption on the outcome of the reader or on the chosen cuts. -/
theorem strict_returns (I : Input) (h : (Exec.core I).length = 0) (a b depth : ℕ) :
    let p := Tandem.reach I a b (widthBoundary I.n)
    let ys := p.repack depth (submission 66283 I.n)
    let get := lookupPackets pairedCode pairedMatch p.lead.state ys
    let route := widthRoute 66283 I.n (widthRest I)
    ∀ i < finishCost 66283 I.n, ∀ j < finishCost 66283 I.n,
      ∃ x y, get i = some x ∧ get j = some y ∧
        (Replay.Batch.back pairedMatch x.label (some y.label) = true ↔
          (route.point j).1 = (route.point i).1) := by
  have hit := (strict_width I h a b depth).choose_spec.2.2.2.2
  intro p ys get route i hi j hj
  have l := (hit i hi).choose_spec
  have r := (hit j hj).choose_spec
  exact ⟨(hit i hi).choose,(hit j hj).choose,l.1,r.1,width_return h hi hj l.2.1 r.2.1⟩

end HasseCounting.Stack.SampleSweep.Segment.Witness.WidthPackets
