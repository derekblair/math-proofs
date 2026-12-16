import MathProofs.ATSPCore.ReadSlot
import MathProofs.ATSPCore.Adapter
import MathProofs.ATSPCore.RecognizeBits

/-! A single flat tape contains the core mask, original matrix, two
factor tables and optional exceptions. Empty slots have no price payload. -/
namespace ATSPCore.Tape
open Circuit Meter
variable {V I J : Type} {b n k m : ℕ}

open Emit
abbrev Key (V I : Type) := V ⊕ V × V ⊕ ((V × I) ⊕ (I × V)) ⊕ V × V
abbrev Table (V I : Type) := Key V I → Field

def slots (n a : ℕ) := n+(n*n+((n*a+a*n)+n*n))

def query : Inlet V I b → Key V I × Option ℕ
  | .inl (.inl (u,v,i)) => (.inr (.inl (u,v)),some i.val)
  | .inl (.inr (p,i)) => (.inr (.inr (.inl p)),i.map Fin.val)
  | .inr (.inl u) => (.inl u,none)
  | .inr (.inr (.inl p)) => (.inr (.inr (.inr p)),none)
  | .inr (.inr (.inr (u,v,i))) => (.inr (.inr (.inr (u,v))),some i.val)

lemma query_bound (i : Inlet V I b) : (query i).2.getD 0 ≤ b := by
  rcases i with ((⟨u,v,j⟩|⟨p,_|j⟩)|u|p|⟨u,v,j⟩) <;>
    simp only [query,Option.map_none,Option.map_some,Option.getD_none,Option.getD_some] <;> omega

set_option synthInstance.maxSize 256
variable [Fintype V] [Fintype I]
local notation "N₀" => Fintype.card V
local notation "A₀" => Fintype.card I

def keys (v : Emit.Order V) (a : Emit.Order I) : Emit.Order (Key V I) :=
  v.sum ((v.pairs v).sum (((v.pairs a).sum (a.pairs v)).sum (v.pairs v)))

def addressOrder (v : Emit.Order V) (a : Emit.Order I) (b : ℕ) : Emit.Order (Address V I b) :=
  (v.pairs (v.pairs (.indices (b+1)))).sum
    (((v.pairs a).sum (a.pairs v)).pairs (Emit.Order.indices (b+1)).option)

def inlets (v : Emit.Order V) (a : Emit.Order I) (b : ℕ) : Emit.Order (Inlet V I b) :=
  (addressOrder v a b).sum (v.sum ((v.pairs v).sum (v.pairs (v.pairs (.indices (b+1))))))

lemma key_count : Fintype.card (Key V I) = slots N₀ A₀ := by
  simp only [Key,Fintype.card_sum,Fintype.card_prod,slots]

def writeTable (v : Emit.Order V) (a : Emit.Order I) (d : Table V I) :=
  serialize d (keys v a).items

def Small (d : Table V I) (b : ℕ) := ∀ i, fits (fieldValue (d i)) b

theorem input_size [Nonempty V] (v : Emit.Order V) (a : Emit.Order I) (d : Table V I)
    (h : (writeTable v a d).length ≤ b) : N₀ ≤ b ∧ A₀ ≤ b ∧ Small d b := by
  obtain ⟨sz,bound⟩ := size_lower d (keys v a).items
  rw [Emit.Order.count,key_count] at sz
  have t := sz.trans h
  have f := factor (show 1 ≤ N₀ from Fintype.card_pos) A₀
  unfold slots at t
  refine ⟨by omega,by omega,fun i => ?_⟩
  exact safe_larger (x := some (fieldValue (d i))) (field_length (d i)).2
    ((bound i ((keys v a).full _)).trans h)

namespace Table
variable (d : Table V I)

def w (u v : V) := fieldValue (d (.inr (.inl (u,v))))
def D (u v : V) := fieldValue (d (.inr (.inr (.inr (u,v)))))
def E (u v : V) := (d (.inr (.inr (.inr (u,v))))).isSome = true

def N : Network V I where
  direct _ _ := False
  price := w d
  emit u i := (d (.inr (.inr (.inl (.inl (u,i)))))).isSome = true
  accept i v := (d (.inr (.inr (.inl (.inr (i,v)))))).isSome = true
  F u i := fieldValue (d (.inr (.inr (.inl (.inl (u,i))))))
  K i v := fieldValue (d (.inr (.inr (.inl (.inr (i,v))))))

noncomputable def S := subsetOf fun v => (d (.inl v)).isSome

def job (h : Small d b) : Instance V I b :=
  ⟨N d,w d,fun u v => h (.inr (.inl (u,v))),
    fun u i => h (.inr (.inr (.inl (.inl (u,i))))),
    fun i v => h (.inr (.inr (.inl (.inr (i,v)))))⟩

omit [Fintype V] [Fintype I] in
theorem exception_fit (h : Small d b) (u v : V) : fits (D d u v) b :=
  h (.inr (.inr (.inr (u,v))))

def Plain := Factors (N d) (S d) (w d) ∧ ∀ u v, ¬ E d u v

end Table

end ATSPCore.Tape
