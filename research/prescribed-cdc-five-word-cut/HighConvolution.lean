import WordRows
import LowConvolution

namespace TripodClosurePure
open TripodTerminal

def rowConv (a b : Flux) (k : Nat) : UInt16 :=
  (List.range 16).foldl
    (fun s i => s ||| lowConv (row a i) (row b (k ^^^ i))) 0

private theorem lowOrFold (f : Nat → UInt16) (ks : List Nat) (acc : UInt16) (v : Nat) :
    has16 (ks.foldl (fun r k => r ||| f k) acc) v.toUInt64=true ↔
      has16 acc v.toUInt64=true ∨ ∃ k∈ks, has16 (f k) v.toUInt64=true := by
  induction ks generalizing acc with
  | nil => simp
  | cons k ks ih =>
    simp only [List.foldl_cons,ih,has16_or,Bool.or_eq_true,List.mem_cons]
    constructor
    · rintro ((h|h)|⟨i,hi,h⟩)
      · exact Or.inl h
      · exact Or.inr ⟨k,Or.inl rfl,h⟩
      · exact Or.inr ⟨i,Or.inr hi,h⟩
    · rintro (h|⟨i,(rfl|hi),h⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr ⟨i,hi,h⟩

theorem rowConv_exact (audit : lowXorAudit=true) (a b : Flux) (k v : Nat)
    (hk : k<16) (hv : v<16) :
    has16 (rowConv a b k) v.toUInt64=true ↔
      ∃ i<16, ∃ j<16, a.contains (16*i+j)=true ∧
        b.contains (16*(k ^^^ i)+(v ^^^ j))=true := by
  unfold rowConv
  rw [lowOrFold]
  have hz : has16 0 v.toUInt64=false := by simp [has16_nat]
  simp only [hz,Bool.false_eq_true,false_or,List.mem_range,low_conv_exact audit _ _ v hv]
  constructor <;> rintro ⟨i,hi,j,hj,h₁,h₂⟩
  · exact ⟨i,hi,j,hj,(contains_row a i j hi hj).trans h₁,
      (contains_row b (k^^^i) (v^^^j) (Nat.xor_lt_two_pow (n:=4) hk hi)
        (Nat.xor_lt_two_pow (n:=4) hv hj)).trans h₂⟩
  · exact ⟨i,hi,j,hj,(contains_row a i j hi hj).symm.trans h₁,
      (contains_row b (k^^^i) (v^^^j) (Nat.xor_lt_two_pow (n:=4) hk hi)
        (Nat.xor_lt_two_pow (n:=4) hv hj)).symm.trans h₂⟩

def wordConv (a b : Flux) : Flux :=
  (List.range 16).foldl (fun f k => addRow' f k (rowConv a b k)) zero

private theorem rowFold (f : Nat → UInt16) (ks : List Nat) (acc : Flux)
    (lim : ∀ k∈ks, k<16) (q v : Nat) (hq : q<16) (hv : v<16) :
    (ks.foldl (fun acc k => addRow' acc k (f k)) acc).contains (16*q+v)=true ↔
      acc.contains (16*q+v)=true ∨ q∈ks ∧ has16 (f q) v.toUInt64=true := by
  induction ks generalizing acc with
  | nil => simp
  | cons k ks ih =>
    have kl : k<16 := lim k (by simp)
    have hks : ∀ i∈ks, i<16 := fun i hi => lim i (by simp [hi])
    simp only [List.foldl_cons,ih _ hks,contains_addRow acc k q v kl hq hv,
      Bool.or_eq_true,List.mem_cons]
    by_cases e : q=k
    · subst k
      simp
      intro _ h
      exact Or.inr h
    · have e' : k≠q := Ne.symm e
      simp [e,e']

theorem wordConv_exact (audit : lowXorAudit=true) (a b : Flux) (q v : Nat)
    (hq : q<16) (hv : v<16) :
    (wordConv a b).contains (16*q+v)=true ↔
      ∃ i<16, ∃ j<16, a.contains (16*i+j)=true ∧
        b.contains (16*(q ^^^ i)+(v ^^^ j))=true := by
  unfold wordConv
  rw [rowFold _ _ _ (fun _ h => List.mem_range.mp h) _ _ hq hv,
    rowConv_exact audit a b q v hq hv,contains_zero]
  simp [hq]

#print axioms rowConv_exact
#print axioms wordConv_exact
end TripodClosurePure
