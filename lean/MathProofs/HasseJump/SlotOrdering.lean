import MathProofs.HasseJump.ExtremaPacketCost

/-! # Numerical order of supports, keys and products

The addresses must be reproducible from the support. Sort the rows by
degree and then by the ranks and flags in numbered token order. Sort
the products in a joint line too, preserving repeated contributions.
-/
namespace HasseJump.Clique.Slots.Syntax.Compiler
open Extrema CountProgram CountProgram.Builder Finset
open scoped Classical
noncomputable section

abbrev Colour := Ink ℕ
abbrev Pins := Finset (Pin Colour)
abbrev Row := Key Colour

def listing (s : Finset ℕ) := s.toList.mergeSort fun x y => decide (x ≤ y)

theorem listing_set (s : Finset ℕ) : (listing s).toFinset = s := by
  have p : (listing s).Perm s.toList := List.mergeSort_perm _ _
  ext i
  rw [List.mem_toFinset,p.mem_iff,mem_toList]

theorem listing_length (s : Finset ℕ) : (listing s).length = s.card := by
  have p : (listing s).Perm s.toList := List.mergeSort_perm _ _
  exact p.length_eq.trans (length_toList s)

def pinId (i : Pin Colour) := 4*i.1.2 + 2*i.1.1.toNat + i.2.toNat

theorem pinId_injective : Function.Injective pinId := by
  rintro ⟨⟨b,i⟩,d⟩ ⟨⟨c,j⟩,e⟩ h
  cases b <;> cases d <;> cases c <;> cases e <;>
    simp [pinId] at h ⊢ <;> omega

def tokens (X : Pins) := X.toList.mergeSort fun i j => decide (pinId i ≤ pinId j)

def digit (u : Row) (i : Pin Colour) : ℕ := 2 * u.1.1 i + if u.1.2 i then 1 else 0

def rowCode (X : Pins) (u : Row) := u.2 :: (tokens X).map (digit u)

private theorem absent {X : Pins} {n : ℕ} {u : Row} (h : u ∈ keys X n)
    {i : Pin Colour} (out : i ∉ X) : u.1.1 i = 0 ∧ ¬ u.1.2 i := by
  obtain ⟨⟨w,s⟩,m,e⟩ := mem_image.mp (mem_product.mp h).1
  have sub : s ⊆ X := mem_powerset.mp (mem_product.mp m).2
  change (SignedBags.rank w,fun j => j ∈ s) = u.1 at e
  rw [← e]
  change SignedBags.rank w i = 0 ∧ i ∉ s
  exact ⟨by rw [SignedBags.rank,dite_eq_right out],fun a => out (sub a)⟩

private theorem digits_agree {u v : Row} {xs : List (Pin Colour)}
    (h : xs.map (digit u) = xs.map (digit v)) {i : Pin Colour} (hi : i ∈ xs) :
    digit u i = digit v i := by
  induction xs with
  | nil => simp at hi
  | cons x xs ih =>
    rw [List.map_cons,List.map_cons,List.cons.injEq] at h
    rcases List.mem_cons.mp hi with rfl|m
    · exact h.1
    · exact ih h.2 m

theorem rowCode_injective (X : Pins) (n : ℕ) : Set.InjOn (rowCode X) ↑(keys X n) := by
  intro u hu v hv h
  rw [rowCode,rowCode,List.cons.injEq] at h
  have p : (tokens X).Perm X.toList := List.mergeSort_perm _ _
  have atPin (i : Pin Colour) : u.1.1 i = v.1.1 i ∧ (u.1.2 i ↔ v.1.2 i) := by
    by_cases m : i ∈ X
    · have e := digits_agree h.2 (p.mem_iff.mpr (mem_toList.mpr m))
      by_cases a : u.1.2 i <;> by_cases b : v.1.2 i <;>
        simp [digit,a,b] at e ⊢ <;> omega
    · obtain ⟨a,b⟩ := absent hu m
      obtain ⟨c,d⟩ := absent hv m
      exact ⟨a.trans c.symm,iff_of_false b d⟩
  exact Prod.ext (Prod.ext (funext fun i => (atPin i).1)
    (funext fun i => propext (atPin i).2)) h.1

def order (X : Pins) (n : ℕ) : List Row :=
  (keys X n).toList.mergeSort fun u v => compare (rowCode X u) (rowCode X v) != .gt

theorem order_perm (X : Pins) (n : ℕ) : (order X n).Perm (keys X n).toList :=
  List.mergeSort_perm _ _

def sortedLine (l : Line) := l.mergeSort fun i j =>
  decide (i.1 < j.1 ∨ i.1 = j.1 ∧ i.2 ≤ j.2)

theorem sortedLine_perm (l : Line) : (sortedLine l).Perm l := List.mergeSort_perm _ _

theorem sortedLine_spec {p : Plan} {l : Line} {z : ℤ} (h : Denotes p l z) :
    Denotes p (sortedLine l) z := by
  intro q keep
  rw [← h q keep]
  unfold integerLine relative
  exact (((sortedLine_perm l).map _).map _).sum_eq

end
end HasseJump.Clique.Slots.Syntax.Compiler
