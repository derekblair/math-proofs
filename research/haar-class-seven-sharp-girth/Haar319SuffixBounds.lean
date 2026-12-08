import Haar319SelectedTree
namespace Haar319Row

def scalarWeight (c : Nat) : Int := 12*awN c+bwN c

def suffixBounds (k prev : Nat) (pos : Bool) : Int × Int :=
  if k = 0 then (0,0) else
  let P : Int := if pos then ((k+1)/2 : Nat) else (k/2 : Nat)
  let N : Int := (k : Int)-P
  let lowPenalty : Int := if pos && prev == 0 then 1 else if !pos && prev == 1 then 11 else 0
  let highPenalty : Int := if pos && prev == 1 then 11 else if !pos && prev == 0 then 1 else 0
  (-12*N+lowPenalty,12*P-highPenalty)

def liftBounds (v : Int) (lohi : Int × Int) : Int × Int :=
  (v+lohi.1, v+lohi.2)

def stepBounds (k prev : Nat) (pos : Bool) : Int × Int :=
  let c := nextPort prev 0
  let d := nextPort prev 1
  let x := liftBounds (signed pos (scalarWeight c)) (suffixBounds k c (!pos))
  let y := liftBounds (signed pos (scalarWeight d)) (suffixBounds k d (!pos))
  (min x.1 y.1, max x.2 y.2)

theorem suffixBounds_zero (p : Fin 3) (pos : Bool) :
    suffixBounds 0 p.val pos = (0,0) := by
  exact (by decide +kernel : ∀ (p : Fin 3) (pos : Bool), suffixBounds 0 p.val pos = (0,0)) p pos

theorem suffixBounds_step (k : Fin 21) (p : Fin 3) (pos : Bool) :
    suffixBounds (k.val+1) p.val pos = stepBounds k.val p.val pos := by
  exact (by decide +kernel : ∀ (k : Fin 21) (p : Fin 3) (pos : Bool),
    suffixBounds (k.val+1) p.val pos = stepBounds k.val p.val pos) k p pos

def suffixScore (prev : Nat) (pos : Bool) : List Bool → Int
  | [] => 0
  | x::xs =>
    let c := nextPort prev x.toNat
    signed pos (scalarWeight c) + suffixScore c (!pos) xs

theorem suffixBounds_cover (bits : List Bool) (prev : Nat) (hp : prev < 3)
    (pos : Bool) (hk : bits.length ≤ 21) :
    (suffixBounds bits.length prev pos).1 ≤ suffixScore prev pos bits ∧
    suffixScore prev pos bits ≤ (suffixBounds bits.length prev pos).2 := by
  induction bits generalizing prev pos with
  | nil =>
    simp [suffixScore, suffixBounds_zero ⟨prev,hp⟩ pos]
  | cons x xs ih =>
    have kl : xs.length < 21 := by simp at hk; omega
    have kk : xs.length ≤ 21 := by omega
    simp only [List.length_cons]
    rw [show suffixBounds (xs.length+1) prev pos = stepBounds xs.length prev pos from
      suffixBounds_step ⟨xs.length,kl⟩ ⟨prev,hp⟩ pos]
    cases x
    · have ht : nextPort prev 0 < 3 := Nat.mod_lt _ (by decide)
      obtain ⟨a,b⟩ := ih (nextPort prev 0) ht (!pos) kk
      simp only [stepBounds,liftBounds,suffixScore,Bool.toNat_false]
      exact ⟨Int.le_trans (Int.min_le_left _ _) (Int.add_le_add_left a _),
        Int.le_trans (Int.add_le_add_left b _) (Int.le_max_left _ _)⟩
    · have ht : nextPort prev 1 < 3 := Nat.mod_lt _ (by decide)
      obtain ⟨a,b⟩ := ih (nextPort prev 1) ht (!pos) kk
      simp only [stepBounds,liftBounds,suffixScore,Bool.toNat_true]
      exact ⟨Int.le_trans (Int.min_le_right _ _) (Int.add_le_add_left a _),
        Int.le_trans (Int.add_le_add_left b _) (Int.le_max_right _ _)⟩

theorem scalar_sign_iff (a b : Int) (hb : -11 ≤ b ∧ b ≤ 11) :
    0 ≤ 12*a+b ↔ (0 < a ∨ (a = 0 ∧ 0 ≤ b)) := by omega

#print axioms suffixBounds_zero
#print axioms suffixBounds_step
#print axioms suffixBounds_cover
#print axioms scalar_sign_iff

def scalarScore (s : ChargedRow) : Int := 12*s.a+s.b

theorem scalarScore_step (s : ChargedRow) (c : Nat) :
    scalarScore (chargedPort s c) = scalarScore s + signed s.state.1 (scalarWeight c) := by
  cases hp : s.state.1 <;> simp [scalarScore,chargedPort,scalarWeight,signed,hp] <;> omega

theorem scalarScore_suffix (s : ChargedRow) (prev : Nat) (bits : List Bool) :
    scalarScore ((portsBits prev bits).foldl chargedPort s) =
      scalarScore s + suffixScore prev s.state.1 bits := by
  induction bits generalizing s prev with
  | nil => simp [portsBits,suffixScore]
  | cons x xs ih =>
    simp only [portsBits,List.foldl_cons]
    rw [ih, scalarScore_step]
    simp only [suffixScore,chargedPort,directPort,Int.add_assoc]

theorem suffix_skip_negative (s : ChargedRow) (p : Nat) (hp : p < 3)
    (bits : List Bool) (length : bits.length ≤ 21)
    (negative : scalarScore s + (suffixBounds bits.length p s.state.1).2 < 0)
    (hb : -11 ≤ ((portsBits p bits).foldl chargedPort s).b ∧
      ((portsBits p bits).foldl chargedPort s).b ≤ 11) :
    chosen ((portsBits p bits).foldl chargedPort s) = false := by
  let t := (portsBits p bits).foldl chargedPort s
  have h := (suffixBounds_cover bits p hp s.state.1 length).2
  have hs : scalarScore t < 0 := by
    rw [scalarScore_suffix]
    omega
  simp only [chosen,decide_eq_false_iff_not]
  exact fun keep => Int.not_le.mpr hs ((scalar_sign_iff t.a t.b hb).2 keep)

theorem suffix_all_nonnegative (s : ChargedRow) (p : Nat) (hp : p < 3)
    (bits : List Bool) (length : bits.length ≤ 21)
    (positive : 0 ≤ scalarScore s + (suffixBounds bits.length p s.state.1).1)
    (hb : -11 ≤ ((portsBits p bits).foldl chargedPort s).b ∧
      ((portsBits p bits).foldl chargedPort s).b ≤ 11) :
    chosen ((portsBits p bits).foldl chargedPort s) = true := by
  let t := (portsBits p bits).foldl chargedPort s
  have h := (suffixBounds_cover bits p hp s.state.1 length).1
  have hs : 0 ≤ scalarScore t := by
    rw [scalarScore_suffix]
    omega
  exact decide_eq_true ((scalar_sign_iff t.a t.b hb).1 hs)

#print axioms scalarScore_suffix
#print axioms suffix_skip_negative
#print axioms suffix_all_nonnegative

theorem selectedDirect_of_paths (sh sl : Nat → Nat) (s : ChargedRow) (p i k : Nat)
    (h : ∀ bits : List Bool, bits.length = k →
      chargedLeaf sh sl ((portsBits p bits).foldl chargedPort s) (extendIndex i bits) = true) :
    selectedDirect sh sl s p i k = true := by
  induction k generalizing s p i with
  | zero => simpa [portsBits,extendIndex,selectedDirect] using h [] rfl
  | succ k ih =>
    simp only [selectedDirect,Bool.and_eq_true]
    constructor
    · apply ih
      intro bits len
      simpa [portsBits,extendIndex] using h (false::bits) (congrArg Nat.succ len)
    · apply ih
      intro bits len
      simpa [portsBits,extendIndex] using h (true::bits) (congrArg Nat.succ len)

theorem selectedDirect_eq_direct_if_all (sh sl : Nat → Nat) (s : ChargedRow) (p i k : Nat)
    (h : ∀ bits : List Bool, bits.length = k →
      chosen ((portsBits p bits).foldl chargedPort s) = true) :
    selectedDirect sh sl s p i k = directTree sh sl s.state p i k := by
  induction k generalizing s p i with
  | zero =>
    have hh : chosen s = true := h [] rfl
    simp [selectedDirect,chargedLeaf,directTree,hh]
  | succ k ih =>
    have c0 := ih (chargedPort s (nextPort p 0)) (nextPort p 0) (2*i) (fun b l => by
      simpa [portsBits] using h (false::b) (congrArg Nat.succ l))
    have c1 := ih (chargedPort s (nextPort p 1)) (nextPort p 1) (2*i+1) (fun b l => by
      simpa [portsBits] using h (true::b) (congrArg Nat.succ l))
    simp only [selectedDirect,directTree]
    rw [c0,c1] <;> rfl

def prunedSelected (sh sl : Nat → Nat) (s : ChargedRow) (p i : Nat) : Nat → Bool
  | 0 => chargedLeaf sh sl s i
  | j+1 =>
    let b := suffixBounds (j+1) p s.state.1
    let t := scalarScore s
    if t+b.2 < 0 then true else
    if 0 ≤ t+b.1 then directTree sh sl s.state p i (j+1) else
    let c0 := nextPort p 0
    let c1 := nextPort p 1
    prunedSelected sh sl (chargedPort s c0) c0 (2*i) j &&
      prunedSelected sh sl (chargedPort s c1) c1 (2*i+1) j

theorem prunedSelected_eq (sh sl : Nat → Nat) (s : ChargedRow) (p i k : Nat)
    (hp : p < 3) (hk : k ≤ 21)
    (hb : ∀ bits : List Bool, bits.length = k →
      -11 ≤ ((portsBits p bits).foldl chargedPort s).b ∧
       ((portsBits p bits).foldl chargedPort s).b ≤ 11) :
    prunedSelected sh sl s p i k = selectedDirect sh sl s p i k := by
  induction k generalizing s p i with
  | zero => rfl
  | succ k ih =>
    simp only [prunedSelected]
    split
    · rename_i hneg
      symm
      apply selectedDirect_of_paths
      intro bits len
      have hh := suffix_skip_negative s p hp bits (by omega) (by simpa only [len] using hneg) (hb bits len)
      simp [chargedLeaf,hh]
    · split
      · rename_i hpos
        symm
        apply selectedDirect_eq_direct_if_all
        intro bits len
        exact suffix_all_nonnegative s p hp bits (by omega) (by simpa only [len] using hpos) (hb bits len)
      · have c0 := ih (chargedPort s (nextPort p 0)) (nextPort p 0) (2*i)
            (Nat.mod_lt _ (by decide)) (by omega) (fun b l => by
              simpa [portsBits] using hb (false::b) (congrArg Nat.succ l))
        have c1 := ih (chargedPort s (nextPort p 1)) (nextPort p 1) (2*i+1)
            (Nat.mod_lt _ (by decide)) (by omega) (fun b l => by
              simpa [portsBits] using hb (true::b) (congrArg Nat.succ l))
        rw [c0,c1]
        rfl

#print axioms prunedSelected_eq

theorem bwCharge_bounds (l : List Nat) :
    -((l.length : Int)/2) ≤ Haar319.Reversal.charge bwN l ∧
      Haar319.Reversal.charge bwN l ≤ ((l.length : Int)+1)/2 := by
  induction l with
  | nil => simp [Haar319.Reversal.charge]
  | cons p l ih =>
    have h : 0 ≤ bwN p ∧ bwN p ≤ 1 := by unfold bwN; split <;> omega
    simp only [Haar319.Reversal.charge,List.length_cons]
    omega

theorem portsBits_length (p : Nat) (b : List Bool) : (portsBits p b).length = b.length := by
  induction b generalizing p with
  | nil => rfl
  | cons x xs ih => simp [portsBits,ih]

theorem prefixB_bounds (pre : List Nat) (p k : Nat) (len : pre.length + k = 22)
    (bits : List Bool) (hlen : bits.length = k) :
    let v := (portsBits p bits).foldl chargedPort (pre.foldl chargedPort chargedInit)
    (-11 ≤ v.b ∧ v.b ≤ 11) := by
  let w := pre ++ portsBits p bits
  have l : w.length = 22 := by simpa [w,portsBits_length,hlen] using len
  have e : (w.foldl chargedPort chargedInit).b = Haar319.Reversal.charge bwN w := by
    simpa [chargedInit,signed] using (chargedPort_fold chargedInit w).2.1
  have h := bwCharge_bounds w
  rw [l, ← e] at h
  simpa [w,List.foldl_append] using h

theorem prunedPrefix_eq (sh sl : Nat → Nat) (pre : List Nat) (p i k : Nat)
    (hp : p < 3) (hk : k ≤ 21) (len : pre.length+k=22) :
    let s := pre.foldl chargedPort chargedInit
    prunedSelected sh sl s p i k = selectedDirect sh sl s p i k :=
  prunedSelected_eq sh sl _ p i k hp hk (prefixB_bounds pre p k len)

#print axioms prunedPrefix_eq
end Haar319Row
