import MathProofs.HasseJump.ExtremaPacketCost
import MathProofs.HasseJump.SlotDigits

/-! # Numerical order of supports, keys and products

The addresses must be reproducible from the support. Generate rows by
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

open URMTreewidth Sheets SignedBags

theorem token_mem {X : Pins} {i : Pin Colour} : i ∈ tokens X ↔ i ∈ X := by
  have p : (tokens X).Perm X.toList := List.mergeSort_perm _ _
  exact p.mem_iff.trans mem_toList

theorem token_set (X : Pins) : (tokens X).toFinset = X := by
  ext
  rw [List.mem_toFinset,token_mem]

theorem token_nd (X : Pins) : (tokens X).Nodup := by
  have p : (tokens X).Perm X.toList := List.mergeSort_perm _ _
  exact p.nodup_iff.mpr (nodup_toList _)

theorem token_length (X : Pins) : (tokens X).length = X.card := by
  have p : (tokens X).Perm X.toList := List.mergeSort_perm _ _
  exact p.length_eq.trans (length_toList _)

theorem digit_half (u : Row) (i : Pin Colour) : digit u i / 2 = u.1.1 i := by
  unfold digit
  split <;> omega

theorem digit_free (u : Row) (i : Pin Colour) : digit u i % 2 = 1 ↔ u.1.2 i := by
  unfold digit
  by_cases h : u.1.2 i <;> simp [h] <;> omega

theorem encode_mem {X : Pins} {n : ℕ} {u : Row} (m : u ∈ keys X n) :
    rowCode X u ∈ rows n X.card := by
  obtain ⟨v,d⟩ := mem_product.mp m
  obtain ⟨⟨w,s⟩,_,e⟩ := mem_image.mp v
  change (rank w,fun i => i ∈ s) = u.1 at e
  have r : u.1.1 = rank w := congrArg Prod.fst e.symm
  refine rows_mem.mpr ⟨u.2,mem_range.mp d,(tokens X).map (digit u),catalogue_mem.mpr ⟨⟨?_,?_⟩,?_⟩,rfl⟩
  · rw [List.length_map,token_length]
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    have lt := rank_lt_size w (token_mem.mp hi)
    have h := digit_half u i
    rw [r] at h
    omega
  · simp only [ranks,List.map_map,Function.comp_def,digit_half,r]
    exact dense_rank (token_set X) w

/-- The decoding is used only to compare with the abstract finite table. -/
def decodeRow (X : Pins) (c : List ℕ) : Row :=
  (norm X (lookup (tokens X) (ranks 2 c.tail))
    (fun i => lookup (tokens X) c.tail i % 2 = 1),c.getD 0 0)

theorem decode_mem {X : Pins} {n : ℕ} {c : List ℕ} (m : c ∈ rows n X.card) :
    decodeRow X c ∈ keys X n ∧ rowCode X (decodeRow X c) = c := by
  obtain ⟨j,hj,l,hl,rfl⟩ := rows_mem.mp m
  obtain ⟨⟨len,_⟩,ok⟩ := catalogue_mem.mp hl
  have size : l.length = (tokens X).length := len.trans (token_length X).symm
  have back := dense_lookup (token_set X) (token_nd X)
    (show (ranks 2 l).length = (tokens X).length by rw [ranks,List.length_map,size]) ok
  refine ⟨mem_product.mpr ⟨view_mem _ _ _,mem_range.mpr hj⟩,congrArg (List.cons j) ?_⟩
  refine Eq.trans (List.map_congr_left ?_) (map_lookup (token_nd X) size)
  intro i hi
  have v := lookup_map hi (rank (compress X (lookup (tokens X) (ranks 2 l))))
  rw [back] at v
  have div : lookup (tokens X) (ranks 2 l) i = lookup (tokens X) l i / 2 := by
    have t := congrArg (ranks 2) (map_lookup (token_nd X) size)
    simp only [ranks,List.map_map,Function.comp_def] at t
    have half := lookup_map hi (fun z => lookup (tokens X) l z / 2)
    rw [t] at half
    exact half
  have half := digit_half (decodeRow X (j :: l)) i
  have bit := digit_free (decodeRow X (j :: l)) i
  change _ = rank (compress X (lookup (tokens X) (ranks 2 l))) i at half
  change _ ↔ i ∈ X ∧ lookup (tokens X) l i % 2 = 1 at bit
  rw [← v,div] at half
  rw [and_iff_right (token_mem.mp hi)] at bit
  omega

def order (X : Pins) (n : ℕ) : List Row :=
  (rows n X.card).map (decodeRow X)

theorem order_codes (X : Pins) (n : ℕ) :
    (order X n).map (rowCode X) = rows n X.card := by
  rw [order,List.map_map]
  refine Eq.trans (List.map_congr_left (g := id) ?_) (List.map_id _)
  exact fun _ h => (decode_mem h).2

theorem order_perm (X : Pins) (n : ℕ) : (order X n).Perm (keys X n).toList := by
  have nd : ((order X n).map (rowCode X)).Nodup := by rw [order_codes]; exact rows_nd _ _
  apply (List.perm_ext_iff_of_nodup (List.Nodup.of_map _ nd) (nodup_toList _)).mpr
  intro u
  rw [order,List.mem_map,mem_toList]
  constructor
  · rintro ⟨c,m,rfl⟩
    exact (decode_mem m).1
  · intro h
    have m := encode_mem h
    have d := decode_mem m
    exact ⟨_,m,rowCode_injective X n d.1 h d.2⟩

theorem decode_code {X : Pins} {n : ℕ} {u : Row} (h : u ∈ order X n) :
    decodeRow X (rowCode X u) = u := by
  have m := mem_toList.mp ((order_perm X n).mem_iff.mp h)
  have d := decode_mem (encode_mem m)
  exact rowCode_injective X n d.1 m d.2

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
