import Haar319DirectTree
import Haar319TreeDecode
import Haar319SelectedCheck

namespace Haar319Row
open Haar319.Reversal

structure ChargedRow where
  state : Bool × Row7
  a : Int
  b : Int

def signed (pos : Bool) (x : Int) : Int := if pos then x else -x

def chargedPort (s : ChargedRow) (c : Nat) : ChargedRow :=
  ⟨directPort s.state c, s.a + signed s.state.1 (awN c),
    s.b + signed s.state.1 (bwN c)⟩

def chargedInit : ChargedRow := ⟨(true, ⟨0,0,0,0,0,0,0⟩), 0, 0⟩

def chosen (s : ChargedRow) : Bool :=
  decide (0 < s.a ∨ (s.a = 0 ∧ 0 ≤ s.b))

def chargedLeaf (shift whereAt : Nat → Nat) (s : ChargedRow) (index : Nat) : Bool :=
  !chosen s || (owner shift whereAt (directKey s.state.2) == index)

def selectedDirect (shift whereAt : Nat → Nat) (s : ChargedRow) (prev index : Nat) : Nat → Bool
  | 0 => chargedLeaf shift whereAt s index
  | k+1 =>
    let c0 := nextPort prev 0
    let c1 := nextPort prev 1
    selectedDirect shift whereAt (chargedPort s c0) c0 (2*index) k &&
      selectedDirect shift whereAt (chargedPort s c1) c1 (2*index+1) k

def portsBits (prev : Nat) : List Bool → List Nat
  | [] => []
  | x :: xs => let c := nextPort prev x.toNat; c :: portsBits c xs

def extendIndex (index : Nat) : List Bool → Nat
  | [] => index
  | x :: xs => extendIndex (2*index+x.toNat) xs

theorem selectedDirect_sound (shift whereAt : Nat → Nat) (s : ChargedRow)
    (prev index : Nat) (bits : List Bool)
    (h : selectedDirect shift whereAt s prev index bits.length = true) :
    chargedLeaf shift whereAt ((portsBits prev bits).foldl chargedPort s)
      (extendIndex index bits) = true := by
  induction bits generalizing s prev index with
  | nil => exact h
  | cons x xs ih =>
    simp only [List.length_cons, selectedDirect, Bool.and_eq_true] at h
    cases x
    · simpa [portsBits, extendIndex] using ih _ _ _ h.1
    · simpa [portsBits, extendIndex] using ih _ _ _ h.2

theorem chargedPort_fold (s : ChargedRow) (w : List Nat) :
    let t := w.foldl chargedPort s
    t.a = s.a + signed s.state.1 (charge awN w) ∧
    t.b = s.b + signed s.state.1 (charge bwN w) ∧
    (t.state.1,t.state.2.toArray) = w.foldl applyPort (s.state.1,s.state.2.toArray) := by
  induction w generalizing s with
  | nil => rcases s with ⟨⟨pos,r⟩,a,b⟩; cases pos <;> simp [charge,signed]
  | cons c w ih =>
    simp only [List.foldl_cons, charge]
    have hh := ih (chargedPort s c)
    have ia := hh.1
    have ib := hh.2.1
    constructor
    · rw [ia]
      cases hp : s.state.1 <;> simp [chargedPort,directPort,hp,signed] <;> omega
    · constructor
      · rw [ib]
        cases hp : s.state.1 <;> simp [chargedPort,directPort,hp,signed] <;> omega
      · simpa [chargedPort,directPort,applyPort,directMove_array] using hh.2.2

#print axioms selectedDirect_sound
#print axioms chargedPort_fold

theorem portsBits_decode (code k prev : Nat) :
    portsBits prev (bitsOf code k) = extraPorts code prev k := by
  induction k generalizing prev with
  | zero => rfl
  | succ k ih =>
    have d : (code / 2^k % 2 == 1).toNat = code / 2^k % 2 := by
      have h : code / 2^k % 2 = 0 ∨ code / 2^k % 2 = 1 := by omega
      rcases h with h|h <;> simp [h]
    simp [bitsOf,portsBits,d,nextPort,extraPorts,ih]

theorem extendIndex_decode (code k index : Nat) :
    extendIndex index (bitsOf code k) = 2^k*index + code % 2^k := by
  induction k generalizing index with
  | zero => simp [bitsOf,extendIndex,Nat.mod_one]
  | succ k ih =>
    have d : (code / 2^k % 2 == 1).toNat = code / 2^k % 2 := by
      have h : code / 2^k % 2 = 0 ∨ code / 2^k % 2 = 1 := by omega
      rcases h with h|h <;> simp [h]
    simp only [bitsOf,extendIndex,d,ih,Nat.pow_succ,Nat.mod_mul]
    simp [Nat.mul_add,Nat.mul_assoc,Nat.add_comm,Nat.add_left_comm]

theorem chargedLeaf_word (shift whereAt : Nat → Nat) (w : List Nat) (i : Nat) :
    chargedLeaf shift whereAt (w.foldl chargedPort chargedInit) i =
      (!selected w || (owner shift whereAt (key (endpoint w)) == i)) := by
  have h := chargedPort_fold chargedInit w
  have ea : (w.foldl chargedPort chargedInit).a = charge awN w := by
    simpa [chargedInit,signed] using h.1
  have eb : (w.foldl chargedPort chargedInit).b = charge bwN w := by
    simpa [chargedInit,signed] using h.2.1
  have er : (w.foldl chargedPort chargedInit).state.2.toArray = endpoint w := by
    exact congrArg Prod.snd h.2.2
  simp only [chargedLeaf,chosen,selected,ea,eb,directKey_array,er]

theorem full_selectedDirect_implies (shift whereAt : Nat → Nat)
    (h : ∀ c < 3, selectedDirect shift whereAt (chargedPort chargedInit c) c c 21 = true) :
    selectedCheck shift whereAt (List.range M) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  have hi' := List.mem_range.mp hi
  change i < 6291456 at hi'
  let c := i / 2^21
  have hc : c < 3 := by
    change i / 2097152 < 3
    omega
  have ht : selectedDirect shift whereAt (chargedPort chargedInit c) c c (bitsOf i 21).length = true := by
    rw [bitsOf_length]
    exact h c hc
  have H := selectedDirect_sound shift whereAt (chargedPort chargedInit c) c c (bitsOf i 21) ht
  rw [portsBits_decode, extendIndex_decode] at H
  have idx : 2^21*c + i % 2^21 = i := Nat.div_add_mod i (2^21)
  rw [idx] at H
  change chargedLeaf shift whereAt ((word i).foldl chargedPort chargedInit) i = true at H
  exact (chargedLeaf_word shift whereAt (word i) i).symm ▸ H

#print axioms full_selectedDirect_implies
end Haar319Row
