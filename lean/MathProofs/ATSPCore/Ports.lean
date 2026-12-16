import MathProofs.ATSPCore.Boolean
import MathProofs.ATSPCore.Greedy
import MathProofs.ATSPCore.Tests
import Mathlib.Data.Fintype.Sum

/-! A recognition instance is presented to the circuit solely by
two's-complement price bits, availability flags and a retained mask.
The parameters of the circuit are the sizes and the capped depth. -/
noncomputable section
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

def fields (a : Instance V I b) : Address V I b → Bool
  | .inl (u,v,i) => decide (digit (a.w u v) i.val)
  | .inr (.inl (u,i),none) => decide (a.N.emit u i)
  | .inr (.inr (i,v),none) => decide (a.N.accept i v)
  | .inr (.inl (u,i),some j) => decide (digit (a.N.F u i) j.val)
  | .inr (.inr (i,v),some j) => decide (digit (a.N.K i v) j.val)

def vector (S : Finset V) (v : V) : Bool := decide (v ∈ S)

def load (z : Instance V I b × Finset V) := Sum.elim (fields z.1) (vector z.2)

lemma loaded :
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

lemma mask_loaded : mask Prod.snd ⊆ given (load (V := V) (I := I) (b := b)) := by
  rintro _ ⟨v,rfl⟩
  exact ⟨.inr v,by ext; simp [load,vector]⟩

def inputBits (n a b : ℕ) := n*(n*(b+1))+(n*a+a*n)*(b+2)

/-- The greedy witness for the deletion order `l`. -/
def emittedIn (l : List V) (a : Instance V I b) (L : ℕ) (S : Finset V) :=
  witnessIn (a.N.high a.w) (a.N.low a.w) L l S

variable [Fintype V] [Fintype I]

theorem fields_count (V I : Type) [Fintype V] [Fintype I] (b : ℕ) :
    Fintype.card (Address V I b) = inputBits (Fintype.card V) (Fintype.card I) b := by
  simp [Address,inputBits,Fintype.card_sum,Fintype.card_prod,Fintype.card_option]

def obstructionGates (n a b L : ℕ) := oracleCost n (testCost a b) L

abbrev Engine (V I : Type) (b : ℕ) := Net (Address V I b ⊕ V) V

def emitted (a : Instance V I b) (L : ℕ) (S : Finset V) :=
  witness (a.N.high a.w) (a.N.low a.w) L S

theorem compile_oracle (V I : Type) [Fintype V] [Fintype I] (b L : ℕ) :
    ∃ c : Engine V I b,
      c.ops.length ≤ obstructionGates (Fintype.card V) (Fintype.card I) b L ∧
      ∀ a S, c.run (load (a,S)) = vector (emitted a L S) := by
  let x := load (V := V) (I := I) (b := b)
  let y := fun z : Instance V I b × Finset V => fun v => v ∈ emitted z.1 L z.2
  have t := loaded (V := V) (I := I) (b := b)
  have e : Edges (given x) (testCost (Fintype.card I) b)
      (fun z => z.1.N.high z.1.w) (fun z => z.1.N.low z.1.w) := ⟨t.high,t.low⟩
  obtain ⟨c,h,g⟩ := compile x y (oracle_gates e mask_loaded L)
  refine ⟨c,h,fun a S => funext fun v => ?_⟩
  exact Bool.eq_iff_iff.mpr ((g (a,S) v).trans (by simp [vector,y]))

end ATSPCore.Circuit
