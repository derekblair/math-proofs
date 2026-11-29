import Init
import Orbits

namespace ImageNine
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem atBound (k : Kind) (m a : Nat) : atPoint k m a < 9 := by
  cases k
  · exact Nat.mod_lt _ (by decide)
  · simp only [atPoint]
    have h := Nat.mod_lt (m / 27 * (a / 3) + m / 9 % 3 * (a % 3)) (by decide : 0 < 3)
    have h' := Nat.mod_lt (m / 3 % 3 * (a / 3) + m % 3 * (a % 3)) (by decide : 0 < 3)
    omega

def Inv (k : Kind) (m : Nat) : Prop :=
  m < bound k ∧ ∀ a b, a < 9 → b < 9 → atPoint k m a = atPoint k m b → a = b

def noClash (k : Kind) (m : Nat) : Bool :=
  (List.range 9).all fun a => (List.range 9).all fun b =>
    a == b || !(atPoint k m a == atPoint k m b)

theorem invCyc : (List.range 9).all (fun m => invertible .cyc m == noClash .cyc m) = true :=
  by decide
theorem invElm : (List.range 81).all (fun m => invertible .elm m == noClash .elm m) = true :=
  by decide

theorem invIffNoClash (k : Kind) (m : Nat) (hm : m < bound k) :
    invertible k m = noClash k m := by
  have all : (List.range (bound k)).all (fun m => invertible k m == noClash k m) = true := by
    cases k
    · exact invCyc
    · exact invElm
  exact beq_iff_eq.mp (List.all_eq_true.mp all m (List.mem_range.mpr hm))

theorem invertibleSound {k m} (h : invertible k m = true) : Inv k m := by
  have hh : m < bound k := (Bool.and_eq_true _ _).mp h |>.1 |> of_decide_eq_true
  refine ⟨hh, ?_⟩
  rw [invIffNoClash k m hh] at h
  intro a b ha hb hab
  have h' := List.all_eq_true.mp (List.all_eq_true.mp h a
      (List.mem_range.mpr ha)) b (List.mem_range.mpr hb)
  simpa [hab] using h'

theorem invertibleComplete {k m} (h : Inv k m) : invertible k m = true := by
  rw [invIffNoClash k m h.1]
  apply List.all_eq_true.mpr
  intro a ha
  apply List.all_eq_true.mpr
  intro b hb
  by_cases z : atPoint k m a = atPoint k m b
  · simp [h.2 a b (List.mem_range.mp ha) (List.mem_range.mp hb) z]
  · simp [z]

def Conjugates (k : Kind) (c m n : Nat) : Prop :=
  ∀ a, a < 9 → atPoint k c (atPoint k m a) = atPoint k n (atPoint k c a)

theorem intertwineSound {k c m n} (h : intertwine k c m n = true) :
    Conjugates k c m n := by
  intro a ha
  exact beq_iff_eq.mp <| List.all_eq_true.mp h a (List.mem_range.mpr ha)

theorem actionWitness (k : Kind) (m : Nat) (hm : m < bound k)
    (hi : invertible k m = true) (hne : m ≠ neg k) :
    ∃ (R : Nat × List (Nat × Nat)) (c : Nat),
      R ∈ rows k ∧ Inv k c ∧ Conjugates k c m R.1 := by
  have all : (List.range (bound k)).all (actionCheck k) = true := by
    cases k
    · exact cycActionsOK
    · exact elmActionsOK
  have h := List.all_eq_true.mp all m (List.mem_range.mpr hm)
  change (!(invertible k m && m != neg k) ||
      ((rows k).any (fun R => R.1 == ((acts k)[m]?.getD (0,0)).1) &&
      invertible k ((acts k)[m]?.getD (0,0)).2 &&
      intertwine k ((acts k)[m]?.getD (0,0)).2 m ((acts k)[m]?.getD (0,0)).1)) = true at h
  have hn : (m != neg k) = true := by simp [hne]
  simp only [hi, hn, Bool.and_self, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h
  obtain ⟨R,hR,he⟩ := List.any_eq_true.mp h.1.1
  refine ⟨R,_,hR,invertibleSound h.1.2,?_⟩
  rw [beq_iff_eq.mp he]
  exact intertwineSound h.2

theorem pairWitness (k : Kind) (r : Nat × List (Nat × Nat)) (T : PairTable)
    (hrT : (r,T) ∈ (rows k).zip (tables k))
    (a b : Nat) (ha : a < 9) (hb : b < 9) (hne : a ≠ b) :
    ∃ x y d, (x,y) ∈ r.2 ∧ Inv k d ∧ Conjugates k d r.1 r.1 ∧
       atPoint k d a = x ∧ atPoint k d b = y := by
  have h := List.all_eq_true.mp (rowChecks k) (r,T) hrT
  have h := List.all_eq_true.mp h a (List.mem_range.mpr ha)
  have h := List.all_eq_true.mp h b (List.mem_range.mpr hb)
  let v := T[a*9+b]?.getD (0,0,0)
  change ((a == b) || (r.2.contains (v.1,v.2.1) &&
    invertible k v.2.2 && intertwine k v.2.2 r.1 r.1 &&
    atPoint k v.2.2 a == v.1 && atPoint k v.2.2 b == v.2.1)) = true at h
  simp only [Bool.or_eq_true, beq_iff_eq, hne, false_or,
    Bool.and_eq_true, List.contains_iff_mem] at h
  exact ⟨_,_,_,h.1.1.1.1,invertibleSound h.1.1.1.2,
    intertwineSound h.1.1.2,h.1.2,h.2⟩

theorem tableLengths (k) : (rows k).length = (tables k).length := by cases k <;> decide

theorem normalize (k : Kind) (m a b : Nat)
    (hm : m < bound k) (hi : invertible k m = true) (hne : m ≠ neg k)
    (ha : a < 9) (hb : b < 9) (hab : a ≠ b) :
    ∃ n x y c d, (n,x,y) ∈ allReps k ∧ Inv k c ∧ Inv k d ∧
      Conjugates k c m n ∧ Conjugates k d n n ∧
      atPoint k d (atPoint k c a) = x ∧ atPoint k d (atPoint k c b) = y := by
  obtain ⟨r,c,hr,hc,hcm⟩ := actionWitness k m hm hi hne
  obtain ⟨i,h,i_eq⟩ := List.mem_iff_getElem.mp hr
  have hZ : i < ((rows k).zip (tables k)).length := by
    simpa [List.length_zip, ← tableLengths k] using h
  have hT : i < (tables k).length := by simpa [← tableLengths k] using h
  let T := (tables k)[i]
  have hrT : (r,T) ∈ (rows k).zip (tables k) := by
    apply List.mem_of_getElem (h := hZ)
    rw [List.getElem_zip, i_eq]
  have hdiff : atPoint k c a ≠ atPoint k c b :=
    fun hv => hab (hc.2 a b ha hb hv)
  obtain ⟨x,y,d,hrep,hd,hdn,hx,hy⟩ :=
    pairWitness k r T hrT _ _ (atBound ..) (atBound ..) hdiff
  exact ⟨r.1,x,y,c,d,List.mem_flatMap.mpr ⟨r,hr,List.mem_map.mpr ⟨(x,y),hrep,rfl⟩⟩,
    hc,hd,hcm,hdn,hx,hy⟩

#print axioms normalize
#print axioms orbitCountCyc
#print axioms orbitCountElm

end ImageNine
