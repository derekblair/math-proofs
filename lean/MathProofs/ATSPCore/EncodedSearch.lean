import MathProofs.ATSPCore.Binary
import MathProofs.ATSPCore.RecognizeBits

/-! The price bits and both binary parameters are now input data. The
finite family has one entry per possible capped depth. A unary terminal
state selects it and supplies the budget to the depth-first controller. -/
noncomputable section
namespace ATSPCore.Meter
open Finset Circuit
open scoped Classical
variable {V I X Y : Type} {b L k m n a t u p q w : ℕ}

variable [Fintype V]
local notation "n₀" => Fintype.card V

abbrev BankOf (V I : Type) [Fintype V] (b : ℕ) :=
  Fin (Fintype.card V+1) → Engine V I b

def addressOf (n x : ℕ) : Fin (n+1) := ⟨min x n,Nat.lt_succ_of_le (min_le_right ..)⟩

def encoded (o : Emit.Order V) (c : BankOf V I b) (data : Address V I b → Bool)
    (depth budget : List Bool) :=
  (decode (n₀-1) depth).seq (n₀+1) fun t =>
    (decode n₀ budget).seq (n₀+1) fun m =>
      Run.pre 1 1 (traverse o (c (addressOf n₀ t)) data m (fun _ => true))

def decodeTime (n i j : ℕ) := decodeFee (n-1) i + decodeFee n j + 1

/-- One generated engine for each capped depth. -/
def generatedBank (V I : Type) [Fintype V] [Fintype I] [Emit.Enum V] [Emit.Enum I]
    [DecidableEq V] (b : ℕ) : BankOf V I b :=
  fun i => oracleNet V I b i.val

theorem encoded_generated [Fintype I] [Emit.Enum V] [Emit.Enum I] [DecidableEq V] (b : ℕ) :
    let n := Fintype.card V
    let a := Fintype.card I
    let c := generatedBank V I b
    (∀ i, (c i).ops.length ≤ obstructionGates n a b i.val) ∧
      ∀ (o : Emit.Order V) (d : Instance V I b) (depth budget : List Bool),
        let z := encoded o c (fields d) depth budget
        let t := cap V (number depth)
        let m := min (number budget) n
        let g := obstructionGates n a b t
        SearchAnswer d (number depth) (number budget) z.value ∧
        z.ticks ≤ decodeTime n depth.length budget.length + time n g t m ∧
        z.peak ≤ 6*n+6+live n g m := by
  let n := Fintype.card V
  set c := generatedBank V I b
  have le (i : Fin (n+1)) : (c i).ops.length ≤ obstructionGates n (Fintype.card I) b i.val :=
    oracle_size ..
  refine ⟨le,fun o d depth budget => ?_⟩
  let t := cap V (number depth)
  let i := addressOf n t
  have ix : i.val = t := min_eq_left (by unfold t cap n; omega)
  have he : Implements (c i) d t := by
    have h : Implements (c i) d i.val := oracle_implements d i.val
    rw [ix] at h
    exact h
  have hl := le i
  rw [ix] at hl
  have answer := search_answer (L := number depth) o he (number budget)
  have charge := traversal_bill o he hl (min (number budget) n) univ
  rw [start_mask] at charge
  obtain ⟨e,u,p⟩ := decode_ok (n-1) depth
  obtain ⟨f,v,q⟩ := decode_ok n budget
  dsimp only [encoded,Run.seq,Run.pre]
  rw [e,f]
  refine ⟨answer,?_,?_⟩
  · change _ + (_ + (1+(traverse o (c i) (fields d) _ _).ticks)) ≤ _
    unfold decodeTime
    have := charge.1
    unfold i t n cap at *
    omega
  have := charge.2
  unfold i t n cap at *
  omega

theorem encoded_search (V I : Type) [Fintype V] [Fintype I] (b : ℕ) :
    let n := Fintype.card V
    let a := Fintype.card I
    ∃ c : BankOf V I b,
      (∀ i, (c i).ops.length ≤ obstructionGates n a b i.val) ∧
      ∀ (o : Emit.Order V) (d : Instance V I b) (depth budget : List Bool),
        let z := encoded o c (fields d) depth budget
        let t := cap V (number depth)
        let m := min (number budget) n
        let g := obstructionGates n a b t
        SearchAnswer d (number depth) (number budget) z.value ∧
        z.ticks ≤ decodeTime n depth.length budget.length + time n g t m ∧
        z.peak ≤ 6*n+6+live n g m :=
  let _ : Emit.Enum V := ⟨Emit.Order.all V⟩
  let _ : Emit.Enum I := ⟨Emit.Order.all I⟩
  ⟨_,encoded_generated b⟩

end ATSPCore.Meter
