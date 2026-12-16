import MathProofs.ATSPCore.Switch

/-! A shared signed accumulator over a masked table. Only the low B+1 bits are used, so intermediate additions can wrap. -/
noncomputable section
namespace ATSPCore.Chip
open Finset Circuit
open scoped Classical
variable {X V : Type} {G H : Bank X} {b B k : ℕ} {s : X → State V}
  {w : X → Hungarian.Table V} {R U : X → Finset V}

def bundle (B : ℕ) (f : X → ℤ) : Bank X :=
  Set.range fun i : Fin (B+1) => fun x => digit (f x) i

lemma digits {f : X → ℤ} (h : bundle B f ⊆ G) : WordBits G 0 (B+1) f :=
  fun i hi => Has.input (h ⟨⟨i,hi⟩,rfl⟩)

lemma recordBits {f : X → ℤ} (h : WordBits G k (B+1) f) :
    Makes G ((B+1)*k) (bundle B f) := by
  simpa only [Fintype.card_fin,bundle] using make (fun i : Fin (B+1) => fun x => digit (f x) i)
    (fun i => h i i.isLt)

def sumFee (n B t : ℕ) := (B+1)*1+n*((B+1)*addCost (B+1) t 0)

theorem collect (f : V → X → ℤ) (h : ∀ i, WordBits G k (B+1) (f i)) (A : Finset V) :
    Makes G (sumFee A.card B k) (bundle B (fun x => ∑ i ∈ A, f i x)) := by
  induction A using Finset.induction_on with
  | empty =>
    simp only [sum_empty,sumFee,card_empty,Nat.zero_mul,Nat.add_zero]
    exact recordBits fun i _ => Has.lit G _
  | @insert v A hv ih =>
    let L := bundle B (fun x => ∑ i ∈ A, f i x)
    have a : WordBits (G ∪ L) k (B+1) (f v) := fun i hi =>
      (h v i hi).weaken Set.subset_union_left
    have c : WordBits (G ∪ L) 0 (B+1) (fun x => ∑ i ∈ A, f i x) := digits Set.subset_union_right
    simp only [sum_insert hv,card_insert_of_notMem hv,sumFee]
    rw [Nat.succ_mul A.card,← Nat.add_assoc]
    exact ih.both.trans (recordBits (a.add c))

def gatherFee (n : ℕ) := 0+(n*(0+0+2)+1)+1+(0+1+1+1)+1

variable [Fintype V]
local notation "n" => Fintype.card V

lemma gather (d : Data G b w R U) (r : Ready G B s) (v : V) :
    WordBits G (gatherFee n) (B+1) (fun x =>
      if v ∈ R x then Hungarian.cost (w x) v ((s x).f v) else 0) := by
  intro i hi
  have h := dispatch_bit (fun x => (s x).f v)
    (fun j x => digit (Hungarian.cost (w x) v j) i)
    (r.result v) (fun j => d.read (k := B+1) v j i hi)
  exact (mux (Has.input (d.row v)) h (Has.lit G (digit 0 i))).convert fun x =>
    by by_cases m : v ∈ R x <;> simp [m]

def totalPrice (w : Hungarian.Table V) (R : Finset V) (s : State V) :=
  ∑ x ∈ R, Hungarian.cost w x (s.f x)

lemma gatherAll (d : Data G b w R U) (r : Ready G B s) :
    Makes G (sumFee n B (gatherFee n))
      (bundle B (fun x => totalPrice (w x) (R x) (s x))) := by
  have a := collect _ (gather d r) univ
  simpa only [card_univ,← sum_filter,filter_mem_eq_inter,univ_inter,totalPrice] using a

end ATSPCore.Chip
