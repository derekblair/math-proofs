import MathProofs.ATSPCore.Boolean
import MathProofs.ATSPCore.Greedy
import MathProofs.ATSPCore.Tests
import Mathlib.Data.Fintype.Sum

/-! A recognition instance is presented to the circuit solely by
two's-complement price bits, availability flags and a retained mask.
The parameters of the circuit are the sizes and the capped depth. -/
namespace ATSPCore.Circuit
open Finset
open scoped Classical

variable {V I : Type} {b : ℕ}

structure Instance (V I : Type) (b : ℕ) where
  N : Network V I
  w : V → V → ℤ
  price : ∀ u v, fits (w u v) b
  row : ∀ u i, fits (N.F u i) b
  col : ∀ i v, fits (N.K i v) b

abbrev Address (V I : Type) (b : ℕ) :=
  (V × V × Fin (b+1)) ⊕ ((V × I) ⊕ (I × V)) × Option (Fin (b+1))

noncomputable def fields (a : Instance V I b) : Address V I b → Bool
  | .inl (u,v,i) => decide (digit (a.w u v) i.val)
  | .inr (.inl (u,i),none) => decide (a.N.emit u i)
  | .inr (.inr (i,v),none) => decide (a.N.accept i v)
  | .inr (.inl (u,i),some j) => decide (digit (a.N.F u i) j.val)
  | .inr (.inr (i,v),some j) => decide (digit (a.N.K i v) j.val)

/-- The specification functions decide classically, so they carry no instance arguments. -/
noncomputable def vector (S : Finset V) (v : V) : Bool := decide (v ∈ S)

lemma vector_iff (S : Finset V) (v : V) : vector S v = true ↔ v ∈ S := decide_eq_true_iff

noncomputable def load (z : Instance V I b × Finset V) := Sum.elim (fields z.1) (vector z.2)

def loaded :
    Inputs (given (load (V := V) (I := I) (b := b))) b (fun z => z.1.N) (fun z => z.1.w) := by
  constructor
  · intro u v
    refine ⟨fun z => z.1.price u v,?_⟩
    intro i hi
    exact ⟨.inl (.inl (u,v,⟨i,Nat.lt_succ_of_le hi⟩)),by ext; simp [load,fields]⟩
  · intro u i
    refine ⟨fun z => z.1.row u i,?_⟩
    intro j hj
    exact ⟨.inl (.inr (.inl (u,i),some ⟨j,Nat.lt_succ_of_le hj⟩)),by ext; simp [load,fields]⟩
  · intro i v
    refine ⟨fun z => z.1.col i v,?_⟩
    intro j hj
    exact ⟨.inl (.inr (.inr (i,v),some ⟨j,Nat.lt_succ_of_le hj⟩)),by ext; simp [load,fields]⟩
  · exact fun u i => ⟨.inl (.inr (.inl (u,i),none)),by ext; simp [load,fields]⟩
  · exact fun i v => ⟨.inl (.inr (.inr (i,v),none)),by ext; simp [load,fields]⟩

def mask_loaded : Into (mask Prod.snd) (given (load (V := V) (I := I) (b := b))) :=
  fun _ ⟨v,e⟩ => ⟨.inr v,by subst e; ext; simp [load,vector]⟩

def inputBits (n a b : ℕ) := n*(n*(b+1))+(n*a+a*n)*(b+2)

/-- The greedy witness for the deletion order `l`. -/
noncomputable def emittedIn (l : List V) (a : Instance V I b) (L : ℕ) (S : Finset V) :=
  witnessIn (a.N.high a.w) (a.N.low a.w) L l S

variable [Fintype V] [Fintype I]

theorem fields_count (V I : Type) [Fintype V] [Fintype I] (b : ℕ) :
    Fintype.card (Address V I b) = inputBits (Fintype.card V) (Fintype.card I) b := by
  simp [Address,inputBits,Fintype.card_sum,Fintype.card_prod,Fintype.card_option]

def obstructionGates (n a b L : ℕ) := oracleCost n (testCost a b) L

abbrev Engine (V I : Type) (b : ℕ) := Net (Address V I b ⊕ V) V

noncomputable def emitted (a : Instance V I b) (L : ℕ) (S : Finset V) :=
  witness (a.N.high a.w) (a.N.low a.w) L S

variable [Emit.Enum V] [Emit.Enum I] [DecidableEq V]

/-- The obstruction engine for capped depth `L`, generated from the gate programs. -/
def oracleProgram (V I : Type) [Fintype V] [Fintype I] [Emit.Enum V] [Emit.Enum I] [DecidableEq V]
    (b L : ℕ) :=
  let t := loaded (V := V) (I := I) (b := b)
  oracle_gates (cleanTest (⟨t.high,t.low⟩ :
    Edges _ _ (fun z : Instance V I b × Finset V => z.1.N.high z.1.w)
      (fun z : Instance V I b × Finset V => z.1.N.low z.1.w)) L) mask_loaded

def oracleNet (V I : Type) [Fintype V] [Fintype I] [Emit.Enum V] [Emit.Enum I] [DecidableEq V]
    (b L : ℕ) : Engine V I b := (oracleProgram V I b L).net

theorem oracle_size (b L : ℕ) :
    (oracleNet V I b L).ops.length ≤ obstructionGates (Fintype.card V) (Fintype.card I) b L :=
  (oracleProgram V I b L).size

/-- The engine returns the greedy witness for the deletion order of `Enum`. -/
theorem oracle_run (a : Instance V I b) (L : ℕ) (S : Finset V) :
    (oracleNet V I b L).run (load (a,S)) = vector (emittedIn (Emit.Enum.items V) a L S) :=
  funext fun v => Bool.eq_iff_iff.mpr (((oracleProgram V I b L).compiled (a,S) v).trans (by
    dsimp only
    rw [members_of]
    exact Iff.trans (by unfold emittedIn witnessIn; congr!) (vector_iff _ _).symm))

end ATSPCore.Circuit
