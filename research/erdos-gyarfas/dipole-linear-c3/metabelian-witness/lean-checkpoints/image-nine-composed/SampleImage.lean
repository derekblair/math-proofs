import Sample
import SlitCodeCoordinates
import SignedSlitRows
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

namespace NineAdapter
open NineDag IntegerWitnessChecker AtlasImageChecker
abbrev J3 := ZMod 3 × ZMod 3

variable {G : Type} [AddCommGroup G]

abbrev sampleEval (a b : G) (inc : J3 →+ G) : Eval sampleSpec.dim G :=
  SlitCodeCoordinates.linear4 a b (inc (1,0)) (inc (0,1))

theorem sampleEval_def (a b : G) (inc : J3 →+ G) (r : Row) :
    sampleEval a b inc (vec sampleSpec.dim r) =
      r.getD 0 0 • a + r.getD 1 0 • b +
        inc ((r.getD 2 0 : ZMod 3),(r.getD 3 0 : ZMod 3)) := by
  let u := r.getD 2 0
  let v := r.getD 3 0
  change r.getD 0 0 • a + r.getD 1 0 • b + u • inc (1,0) + v • inc (0,1) =
    r.getD 0 0 • a + r.getD 1 0 • b + inc ((u : ZMod 3),(v : ZMod 3))
  rw [← map_zsmul, ← map_zsmul]
  have hc : u • ((1,0) : J3) + v • ((0,1) : J3) = ((u : ZMod 3),(v : ZMod 3)) := by
    apply Prod.ext <;> simp
  rw [← hc,map_add]
  abel

def sampleCoord (r : Row) : Int × Int :=
  (r.getD 3 0-r.getD 2 0+2*r.getD 1 0,
   r.getD 2 0-r.getD 3 0+r.getD 0 0+2*r.getD 1 0)

private theorem dot01 (r : Row) : dot [0,1] (r.drop 2) = r.getD 3 0 := by
  rcases r with _|⟨u,_|⟨v,_|⟨x,_|⟨y,rs⟩⟩⟩⟩ <;> simp [dot,List.getD]

private theorem dot10 (r : Row) : dot [1,0] (r.drop 2) = r.getD 2 0 := by
  rcases r with _|⟨u,_|⟨v,_|⟨x,_|⟨y,rs⟩⟩⟩⟩ <;> simp [dot,List.getD]

private theorem reportFirst (r ans : Row) :
    atCoordinate (sampleSpec.report r ans) 0 = (sampleCoord r).1 % 3 := by
  change (dot [0,1] (r.drop 2) - r.getD 2 0 + r.getD 0 0 * 0 + r.getD 1 0 * 2) % 3 = _
  rw [dot01]
  unfold sampleCoord
  congr 1
  ring

private theorem reportSecond (r ans : Row) :
    atCoordinate (sampleSpec.report r ans) 1 = (sampleCoord r).2 % 3 := by
  change (dot [1,0] (r.drop 2) - r.getD 3 0 + r.getD 0 0 * 1 + r.getD 1 0 * 2) % 3 = _
  rw [dot10]
  unfold sampleCoord
  congr 1
  ring

structure SampleModel (T : G ≃+ G) (a b : G) (inc : J3 →+ G) : Prop where
  inj : Function.Injective inc
  intertwines : ∀ c : J3, T (inc c) = inc (c.2,c.1)
  first : SignedSlitRows.displacement T a = inc (0,1)
  second : SignedSlitRows.displacement T b = inc (2,2)
  properA : ∀ c : J3, a ≠ inc c
  properB : ∀ c : J3, b ≠ inc c

theorem displacement_eval (T : G ≃+ G) (a b : G) (inc : J3 →+ G)
    (H : SampleModel T a b inc) (r : Row) :
    SignedSlitRows.displacement T (sampleEval a b inc (vec sampleSpec.dim r)) =
      inc ((sampleCoord r).1,(sampleCoord r).2) := by
  rw [sampleEval_def]
  change SignedSlitRows.displacementHom T (_ + _ + _) = _
  rw [map_add,map_add,map_zsmul,map_zsmul]
  have hA : SignedSlitRows.displacementHom T a = inc (0,1) := H.first
  have hB : SignedSlitRows.displacementHom T b = inc (2,2) := H.second
  rw [hA,hB]
  let c : J3 := ((r.getD 2 0 : ZMod 3),(r.getD 3 0 : ZMod 3))
  have hC : SignedSlitRows.displacementHom T (inc c) = inc ((c.2,c.1)-c) := by
    change T (inc c) - inc c = _
    rw [H.intertwines, map_sub]
  change _ + _ + SignedSlitRows.displacementHom T (inc c) = _
  rw [hC,← map_zsmul,← map_zsmul,← map_add,← map_add]
  apply congrArg inc
  apply Prod.ext <;>
    simp [c,sampleCoord,Int.cast_add,Int.cast_sub,Int.cast_mul,
      zsmul_eq_mul] <;> ring

private theorem cast_zero_mod (x : Int) (h : (x : ZMod 3) = 0) : x % 3 = 0 := by
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd x 3).mp h
  exact Int.emod_eq_zero_of_dvd hd

theorem sampleImageSound (T : G ≃+ G) (a b : G) (inc : J3 →+ G)
    (H : SampleModel T a b inc) (r ans : Row) (hlen : ans.length = sampleSpec.first.length)
    (hn : ∃ i : Fin ans.length, atCoordinate (sampleSpec.report r ans) i.val ≠ 0) :
    ¬ Ann (sampleEval a b inc) r := by
  intro van
  have h := displacement_eval T a b inc H r
  change sampleEval a b inc (vec sampleSpec.dim r) = 0 at van
  rw [van] at h
  have z : inc ((sampleCoord r).1,(sampleCoord r).2) = inc 0 := by
    rw [← h, map_zero]
    simp [SignedSlitRows.displacement]
  have zz := H.inj z
  obtain ⟨i,hi⟩ := hn
  have ib := i.isLt
  change ans.length = 2 at hlen
  have it : i.val = 0 ∨ i.val = 1 := by omega
  rcases it with i0|i1
  · rw [i0, reportFirst] at hi
    exact hi (cast_zero_mod _ (congrArg Prod.fst zz))
  · rw [i1, reportSecond] at hi
    exact hi (cast_zero_mod _ (congrArg Prod.snd zz))

private theorem checkResidue (r : Row) (h : residueRow sampleSpec r = true) :
    0 ≤ r.getD 2 0 ∧ r.getD 2 0 < 3 ∧ 0 ≤ r.getD 3 0 ∧ r.getD 3 0 < 3 ∧
      r.drop 2 = [r.getD 2 0, r.getD 3 0] := by
  simp only [residueRow,Bool.and_eq_true,beq_iff_eq] at h
  have hl := h.1
  change r.length = 4 at hl
  rcases r with _|⟨u,_|⟨v,_|⟨x,_|⟨y,rs⟩⟩⟩⟩
  all_goals try simp at hl
  subst rs
  have hx := List.all_eq_true.mp h.2 x (by simp)
  have hy := List.all_eq_true.mp h.2 y (by simp)
  exact ⟨(of_decide_eq_true hx).1,(of_decide_eq_true hx).2,
    (of_decide_eq_true hy).1,(of_decide_eq_true hy).2,rfl⟩

theorem sampleLeafModel (T : G ≃+ G) (a b : G) (inc : J3 →+ G)
    (H : SampleModel T a b inc) : LeafSoundness sampleSpec (sampleEval a b inc) := by
  refine ⟨sampleImageSound T a b inc H, ?_, ?_⟩
  · intro r h hAnn
    simp only [pureObstruction,Bool.and_eq_true,beq_iff_eq] at h
    have hrange := checkResidue r h.1.1.1
    have e := hAnn
    unfold Ann at e
    rw [sampleEval_def,h.1.1.2,h.1.2,zero_zsmul,zero_zsmul,zero_add,zero_add] at e
    have z : ((r.getD 2 0 : ZMod 3),(r.getD 3 0 : ZMod 3)) = (0:J3) :=
      H.inj (e.trans inc.map_zero.symm)
    have hm2 := cast_zero_mod _ (congrArg Prod.fst z)
    have hm3 := cast_zero_mod _ (congrArg Prod.snd z)
    have h2 : r.getD 2 0 = 0 := by omega
    have h3 : r.getD 3 0 = 0 := by omega
    have hb := h.2
    rw [hrange.2.2.2.2,h2,h3] at hb
    simp at hb
  · intro r h hAnn
    simp only [properObstruction,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at h
    let c : J3 := ((r.getD 2 0 : ZMod 3),(r.getD 3 0 : ZMod 3))
    unfold Ann at hAnn
    rw [sampleEval_def] at hAnn
    rcases h.2 with ha|hb
    · rw [ha.1,ha.2,one_zsmul,zero_zsmul,add_zero] at hAnn
      exact H.properA (-c) (by rw [map_neg]; exact eq_neg_iff_add_eq_zero.mpr hAnn)
    · rw [hb.1,hb.2,zero_zsmul,one_zsmul,zero_add] at hAnn
      exact H.properB (-c) (by rw [map_neg]; exact eq_neg_iff_add_eq_zero.mpr hAnn)

theorem sampleInitA (a b : G) (inc : J3 →+ G) : Ann (sampleEval a b inc) [0,0,3,0] := by
  unfold Ann
  rw [sampleEval_def]
  have h : (3 : ZMod 3) = 0 := by decide
  change (0:Int) • a + (0:Int) • b + inc (3,0) = 0
  rw [h]
  simp
  exact inc.map_zero

theorem sampleInitB (a b : G) (inc : J3 →+ G) : Ann (sampleEval a b inc) [0,0,0,3] := by
  unfold Ann
  rw [sampleEval_def]
  have h : (3 : ZMod 3) = 0 := by decide
  change (0:Int) • a + (0:Int) • b + inc (0,3) = 0
  rw [h]
  simp
  exact inc.map_zero

theorem sampleChartRealImage {V R : Type}
    (T : G ≃+ G) (a b : G) (inc : J3 →+ G) (H : SampleModel T a b inc)
    (odd : Nat.card G % 2 = 1) (Adj : V → V → Prop) (holds : R → Prop)
    (realize : ∀ (idx : Nat) (n : Node) (e : Evidence) (P : NineDag.Profile) (w : Witness),
      data002[idx]? = some n → sampleData[idx]? = some e →
      n.profile = some P → e.returnCert = some w →
      Nonempty (Realization (sampleEval a b inc) Adj holds P w)) :
    MetabelianTape.ExistsDyadicCycle Adj :=
  sampleChart _ odd Adj holds (sampleLeafModel T a b inc H) realize
    (sampleInitA a b inc) (sampleInitB a b inc)

#print axioms sampleImageSound
#print axioms sampleLeafModel
#print axioms sampleChartRealImage
end NineAdapter
