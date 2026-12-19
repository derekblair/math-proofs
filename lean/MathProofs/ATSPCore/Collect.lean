import MathProofs.ATSPCore.Switch

/-! A shared signed accumulator over a masked table. Only the low B+1 bits are used, so intermediate additions can wrap. -/
namespace ATSPCore.Chip
open Finset Circuit
open scoped Classical
variable {X V : Type} [DecidableEq V] {G H : Bank X} {b B k : ℕ} {s : X → State V}
  {w : X → Hungarian.Table V} {R U : X → Finset V}

/-- The stored low bits of a word, inlined before compilation. -/
@[reducible, macro_inline] def bundle (B : ℕ) (f : X → ℤ) : Bank X :=
  Bank.of fun i : Fin (B+1) => fun x => digit (f x) i

@[macro_inline] def digits {f : X → ℤ} (h : Into (bundle B f) G) : WordBits G 0 (B+1) f :=
  fun i hi => Has.input (h ⟨⟨i,hi⟩,rfl⟩)

@[macro_inline] def recordBits {f : X → ℤ} (h : WordBits G k (B+1) f) :
    Makes G ((B+1)*k) (bundle B f) :=
  (make (fun i : Fin (B+1) => fun x => digit (f x) i) fun i => h i i.isLt).mono (by simp)

def sumFee (n B t : ℕ) := (B+1)*1+n*((B+1)*addCost (B+1) t 0)

/-- Add the listed words one at a time into a stored accumulator, the last entry first. -/
@[macro_inline] def collect (f : V → X → ℤ) (h : ∀ i, WordBits G k (B+1) (f i)) (l : List V) :
    Makes G (sumFee l.length B k) (bundle B (fun x => (l.map fun i => f i x).sum)) :=
  foldList (D := fun l => Makes G (sumFee l.length B k)
      (bundle B (fun x => (l.map fun i => f i x).sum)))
    ((recordBits (fun i _ => Has.lit G (digit 0 i) : WordBits G 1 (B+1) fun _ => 0)).mono
      (by simp [sumFee]))
    (fun u l prev =>
      let a : WordBits (G ∪ bundle B (fun x => (l.map fun i => f i x).sum)) k (B+1) (f u) :=
        fun i hi => (h u i hi).weaken Into.left
      let c : WordBits (G ∪ bundle B (fun x => (l.map fun i => f i x).sum)) 0 (B+1)
          (fun x => (l.map fun i => f i x).sum) := digits Into.right
      (prev.both.trans (recordBits (a.add c))).mono (by
        simp only [sumFee,List.length_cons]
        have := Nat.add_mul l.length 1 ((B+1)*addCost (B+1) k 0)
        omega))
    l

def gatherFee (n : ℕ) := 0+(n*(0+0+2)+1)+1+(0+1+1+1)+1

variable [Fintype V] [Emit.Enum V]
local notation "n" => Fintype.card V

@[macro_inline] def gather (d : Data G b w R U) (r : Ready G B s) (v : V) :
    WordBits G (gatherFee n) (B+1) (fun x =>
      if v ∈ R x then Hungarian.cost (w x) v ((s x).f v) else 0) := fun i hi =>
  (mux (Has.input (d.row v)) (dispatch_bit (fun x => (s x).f v)
    (fun j x => digit (Hungarian.cost (w x) v j) i)
    (r.result v) (fun j => d.read (k := B+1) v j i hi)) (Has.lit G (digit 0 i))).convert fun x =>
    by by_cases m : v ∈ R x <;> simp [m]

def totalPrice (w : Hungarian.Table V) (R : Finset V) (s : State V) :=
  ∑ x ∈ R, Hungarian.cost w x (s.f x)

@[macro_inline] def gatherAll (d : Data G b w R U) (r : Ready G B s) :
    Makes G (sumFee n B (gatherFee n))
      (bundle B (fun x => totalPrice (w x) (R x) (s x))) :=
  ((collect _ (gather d r) (Emit.Enum.items V)).mono (by rw [Emit.Enum.count])).recast
    fun i x => by
      dsimp only
      rw [Emit.Enum.sum_items,← sum_filter,filter_mem_eq_inter,univ_inter]
      rfl

end ATSPCore.Chip
