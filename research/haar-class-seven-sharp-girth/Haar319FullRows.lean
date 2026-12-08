import Haar319ConcreteLower
import Haar319Witness

namespace Haar319Matrix

def fullRow (A : Sq 7 F251) (i : Fin 8) : Array F251 :=
  #[A i 0, A i 1, A i 2, A i 3, A i 4, A i 5, A i 6, A i 7]

def rowFwd (a : Array F251) (w : Fin 8 → F251) : Array F251 :=
  #[a[0]!, a[1]! + a[0]! * w 1, a[2]! + a[1]! * w 2, a[3]! + a[2]! * w 3, a[4]! + a[3]! * w 4, a[5]! + a[4]! * w 5, a[6]! + a[5]! * w 6, a[7]! + a[6]! * w 7]

def rowBack (a : Array F251) (w : Fin 8 → F251) : Array F251 :=
  let r0 := a[0]!
  let r1 := a[1]! - r0 * w 1
  let r2 := a[2]! - r1 * w 2
  let r3 := a[3]! - r2 * w 3
  let r4 := a[4]! - r3 * w 4
  let r5 := a[5]! - r4 * w 5
  let r6 := a[6]! - r5 * w 6
  let r7 := a[7]! - r6 * w 7
  #[r0,r1,r2,r3,r4,r5,r6,r7]

theorem fullRow_forward (A : Sq 7 F251) (i : Fin 8) (w : Fin 8 → F251) :
    fullRow (A * bidiag w) i = rowFwd (fullRow A i) w := by
  apply congrArg (fun x : List F251 => x.toArray)
  simp [fullRow, right_first]
  exact ⟨right_succ A w i 0, right_succ A w i 1, right_succ A w i 2, right_succ A w i 3, right_succ A w i 4, right_succ A w i 5, right_succ A w i 6⟩

theorem fullRow_backward (A B : Sq 7 F251) (i : Fin 8) (w : Fin 8 → F251)
    (h : B * bidiag w = A) : fullRow B i = rowBack (fullRow A i) w := by
  obtain ⟨h0,hj⟩ := (right_inverse_iff A B w).mp h
  have h1 := hj i (0 : Fin 7)
  have h2 := hj i (1 : Fin 7)
  have h3 := hj i (2 : Fin 7)
  have h4 := hj i (3 : Fin 7)
  have h5 := hj i (4 : Fin 7)
  have h6 := hj i (5 : Fin 7)
  have h7 := hj i (6 : Fin 7)
  change B i 1 = A i 1 - B i 0 * w 1 at h1
  change B i 2 = A i 2 - B i 1 * w 2 at h2
  change B i 3 = A i 3 - B i 2 * w 3 at h3
  change B i 4 = A i 4 - B i 3 * w 4 at h4
  change B i 5 = A i 5 - B i 4 * w 5 at h5
  change B i 6 = A i 6 - B i 5 * w 6 at h6
  change B i 7 = A i 7 - B i 6 * w 7 at h7
  simp only [fullRow, rowBack]
  rw [h7,h6,h5,h4,h3,h2,h1,h0]
  rfl

def fullRowEncoding (i : Fin 8) (s : Bool × genGroup) : Bool × Array F251 :=
  (s.1, fullRow (asMatrix s.2) i)

def fullRowStep (s : Bool × Array F251) (c : Fin 3) : Bool × Array F251 :=
  (!s.1, if c = 0 then s.2 else if s.1 then rowFwd s.2 (chosenWeights c)
    else rowBack s.2 (chosenWeights c))

theorem fullRowEncoding_step (i : Fin 8) (s : Bool × genGroup) (c : Fin 3) :
    fullRowEncoding i (groupStep s c) = fullRowStep (fullRowEncoding i s) c := by
  rcases s with ⟨pos,u⟩
  apply Prod.ext
  · rfl
  by_cases hc : c = 0
  · subst c
    cases pos <;>
      simp [fullRowEncoding, fullRowStep, groupStep, Haar319.GraphBridge.haarStep, groupLaw, port]
  · cases pos with
    | true =>
      change fullRow (asMatrix (u*port c)) i =
        (if c = 0 then fullRow (asMatrix u) i else rowFwd (fullRow (asMatrix u) i) (chosenWeights c))
      rw [ite_eq_right hc, asMatrix_mul, asMatrix_port_ne_zero c hc]
      exact fullRow_forward _ _ _
    | false =>
      change fullRow (asMatrix (u*(port c)⁻¹)) i =
        (if c = 0 then fullRow (asMatrix u) i else rowBack (fullRow (asMatrix u) i) (chosenWeights c))
      rw [ite_eq_right hc]
      apply fullRow_backward
      rw [← asMatrix_port_ne_zero c hc, ← asMatrix_mul]
      simp [mul_assoc]

def concreteStartRow (i : Fin 8) : Bool × Array F251 :=
  (true, fullRow (1 : Sq 7 F251) i)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
theorem concreteRows_close :
    ∀ i : Fin 8,
      Haar319.w46.foldl fullRowStep (concreteStartRow i) = concreteStartRow i ∧
      Haar319.w64.foldl fullRowStep (concreteStartRow i) = concreteStartRow i := by
  decide +kernel

theorem fullRow_ext {A B : Sq 7 F251} (h : ∀ i, fullRow A i = fullRow B i) : A = B := by
  ext i j
  have e := congrArg (fun a : Array F251 => a[j.val]!) (h i)
  fin_cases j <;> exact e

theorem concrete_closed (w : List (Fin 3))
    (h : ∀ i : Fin 8, w.foldl fullRowStep (concreteStartRow i) = concreteStartRow i) :
    w.foldl groupStep (true,1) = (true,1) := by
  have ev (i : Fin 8) :
      fullRowEncoding i (w.foldl groupStep (true,1)) = concreteStartRow i :=
    (Haar319.GraphBridge.encode_fold groupStep fullRowStep (fullRowEncoding i)
      (fullRowEncoding_step i) (true,1) w).trans (h i)
  apply Prod.ext
  · have hs := congrArg (fun t : Bool × Array F251 => t.1) (ev 0)
    exact hs
  · apply asMatrix_inj
    exact fullRow_ext (fun i => congrArg Prod.snd (ev i))

theorem concreteClose46 : Haar319.w46.foldl groupStep (true,1) = (true,1) :=
  concrete_closed _ (fun i => (concreteRows_close i).1)

theorem concreteClose64 : Haar319.w64.foldl groupStep (true,1) = (true,1) :=
  concrete_closed _ (fun i => (concreteRows_close i).2)

#print axioms concreteClose46
#print axioms concreteClose64
#print axioms fullRowEncoding_step
#print axioms fullRow_forward
#print axioms fullRow_backward
end Haar319Matrix
