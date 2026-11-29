import FivePaletteSemantics

namespace MarkedTreeCut.FivePalette

def encodeNibble (f : Fin 4 → Bit) : Fin 16 :=
  ⟨(f 0).val+2*(f 1).val+4*(f 2).val+8*(f 3).val,by
    have h0 := (f 0).val_lt
    have h1 := (f 1).val_lt
    have h2 := (f 2).val_lt
    have h3 := (f 3).val_lt
    omega⟩

def decodeNibble (a : Fin 16) (i : Fin 4) : Bit :=
  if a.val.testBit i.val then 1 else 0

theorem nibbleLeft : ∀ a : Fin 4 → Bit, decodeNibble (encodeNibble a)=a := by decide
theorem nibbleRight : ∀ a, encodeNibble (decodeNibble a)=a := by decide
theorem nibbleXor : ∀ a b : Fin 4 → Bit,
    (encodeNibble (a+b)).val=(encodeNibble a).val ^^^ (encodeNibble b).val := by decide

def pSlice (q : Fin 4→Color) : Fin 4→Bit := fun i => (q i).1
def vSlice (q : Fin 4→Color) : Fin 4→Bit := fun i => (q i).2

def encodeCode (q : Fin 4→Color) : Fin 256 :=
  ⟨16*(encodeNibble (pSlice q)).val+(encodeNibble (vSlice q)).val,by
    have hp := (encodeNibble (pSlice q)).isLt
    have hv := (encodeNibble (vSlice q)).isLt
    omega⟩

theorem code_div (q : Fin 4→Color) :
    (encodeCode q).val/16=(encodeNibble (pSlice q)).val := by
  have hv := (encodeNibble (vSlice q)).isLt
  change (16*(encodeNibble (pSlice q)).val+(encodeNibble (vSlice q)).val)/16=_
  omega

theorem code_mod (q : Fin 4→Color) :
    (encodeCode q).val%16=(encodeNibble (vSlice q)).val := by
  have hv := (encodeNibble (vSlice q)).isLt
  change (16*(encodeNibble (pSlice q)).val+(encodeNibble (vSlice q)).val)%16=_
  omega

def decodeCode (a : Fin 256) (i : Fin 4) : Color :=
  (decodeNibble ⟨a.val/16,by have := a.isLt; omega⟩ i,
   decodeNibble ⟨a.val%16,Nat.mod_lt _ (by decide)⟩ i)

theorem code_left (q : Fin 4→Color) : decodeCode (encodeCode q)=q := by
  funext i
  have e₁ : (⟨(encodeCode q).val/16,by have := (encodeCode q).isLt; omega⟩ : Fin 16)=
      encodeNibble (pSlice q) := Fin.ext (code_div q)
  have e₂ : (⟨(encodeCode q).val%16,Nat.mod_lt _ (by decide)⟩ : Fin 16)=
      encodeNibble (vSlice q) := Fin.ext (code_mod q)
  unfold decodeCode
  rw [e₁,e₂,nibbleLeft,nibbleLeft]
  rfl

theorem code_right (q : Fin 256) : encodeCode (decodeCode q)=q := by
  apply Fin.ext
  have eq₁ : pSlice (decodeCode q)=decodeNibble ⟨q.val/16,by have := q.isLt; omega⟩ := rfl
  have eq₂ : vSlice (decodeCode q)=decodeNibble ⟨q.val%16,Nat.mod_lt _ (by decide)⟩ := rfl
  unfold encodeCode
  simp only [eq₁,eq₂,nibbleRight]
  exact Nat.div_add_mod q.val 16

theorem code_xor (q r : Fin 4→Color) :
    (encodeCode (q+r)).val=(encodeCode q).val ^^^ (encodeCode r).val := by
  have hp : pSlice (q+r)=pSlice q+pSlice r := rfl
  have hv : vSlice (q+r)=vSlice q+vSlice r := rfl
  have hdiv : ((encodeCode q).val ^^^ (encodeCode r).val)/16 =
      (encodeNibble (pSlice (q+r))).val := by
    change ((encodeCode q).val ^^^ (encodeCode r).val) / (2^4) = _
    rw [Nat.xor_div_two_pow]
    change ((encodeCode q).val/16 ^^^ (encodeCode r).val/16)=_
    rw [code_div,code_div,hp,nibbleXor]
  have hmod : ((encodeCode q).val ^^^ (encodeCode r).val)%16 =
      (encodeNibble (vSlice (q+r))).val := by
    change ((encodeCode q).val ^^^ (encodeCode r).val) % (2^4) = _
    rw [Nat.xor_mod_two_pow]
    change ((encodeCode q).val%16 ^^^ (encodeCode r).val%16)=_
    rw [code_mod,code_mod,hv,nibbleXor]
  change 16*(encodeNibble (pSlice (q+r))).val + (encodeNibble (vSlice (q+r))).val = _
  rw [←hdiv,←hmod,Nat.div_add_mod]

theorem code_L (q : Fin 4→Color) :
  (encodeCode (map4 Lmap q)).val=(encodeCode q).val%16*16+(encodeCode q).val/16 := by
  have h₁ : pSlice (map4 Lmap q)=vSlice q := rfl
  have h₂ : vSlice (map4 Lmap q)=pSlice q := rfl
  simp only [encodeCode,h₁,h₂,Fin.val_mk]
  have hp := (encodeNibble (pSlice q)).isLt
  have hv := (encodeNibble (vSlice q)).isLt
  omega

theorem code_R (q : Fin 4→Color) :
  (encodeCode (map4 Rmap q)).val=
     ((encodeCode q).val/16 ^^^ (encodeCode q).val%16)*16+(encodeCode q).val%16 := by
  have h₁ : pSlice (map4 Rmap q)=pSlice q+vSlice q := rfl
  have h₂ : vSlice (map4 Rmap q)=vSlice q := rfl
  rw [code_div,code_mod]
  change 16*(encodeNibble (pSlice (map4 Rmap q))).val +
      (encodeNibble (vSlice (map4 Rmap q))).val = _
  rw [h₁,h₂,nibbleXor,Nat.mul_comm]

theorem code_tau (q : Fin 4→Color) :
  (encodeCode (map4 swapMap q)).val=
    (encodeCode q).val/16*16+((encodeCode q).val/16 ^^^ (encodeCode q).val%16) := by
  have h₁ : pSlice (map4 swapMap q)=pSlice q := rfl
  have h₂ : vSlice (map4 swapMap q)=vSlice q+pSlice q := rfl
  rw [code_div,code_mod]
  change 16*(encodeNibble (pSlice (map4 swapMap q))).val +
      (encodeNibble (vSlice (map4 swapMap q))).val = _
  rw [h₁,h₂,nibbleXor,Nat.mul_comm,Nat.xor_comm]

#print axioms code_left
#print axioms code_right
#print axioms code_xor
#print axioms code_L
#print axioms code_R
#print axioms code_tau
end MarkedTreeCut.FivePalette
