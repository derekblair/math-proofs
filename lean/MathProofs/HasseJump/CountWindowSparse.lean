import MathProofs.HasseJump.CountWindowRun

/-! # The least score window satisfying the table invariant

Choose either zero or one entry in each matrix row. Taking distinct
partial sums at every step can avoid the large gaps between binary
weights. The construction still includes noncovers as required by
Spans. Some of the resulting histogram entries can therefore be zero.
-/

namespace HasseJump.CountProgram.Window
open Finset Sheets HasseTreedepth Param
open Binary (Word value)
open SignedDecisions (bit)
open PrefixRank (fiber)

section
variable {V : Type} [Fintype V] (w : Weight V)

private def choices (x : V) : Finset ℤ :=
  insert 0 (univ.image fun y => w (x,y))

private def sums : List V → Finset ℤ
  | [] => {0}
  | x :: xs => (choices w x ×ˢ sums xs).image fun t => t.1 + t.2

private def rowValue (x : V) (f : V → Bool) : ℤ :=
  ∑ y, if f y = true then w (x,y) else 0

private def subtotal (T : Arcs V) (xs : List V) : ℤ :=
  (xs.map fun x => rowValue w x (T x)).sum

private theorem row_mem (x : V) (T : Arcs V) (ok : OutOk T) :
    rowValue w x (T x) ∈ choices w x := by
  unfold choices
  by_cases h : ∃ y, T x y = true
  · obtain ⟨y,hy⟩ := h
    rw [rowValue,sum_eq_single_of_mem y (mem_univ _)]
    · rw [if_pos hy]
      exact mem_insert.mpr (.inr (mem_image.mpr ⟨y,mem_univ _,rfl⟩))
    · intro z _ ne
      exact if_neg (fun hz => ne (ok x z y hz hy))
  · have off : ∀ y, T x y ≠ true := fun y a => h ⟨y,a⟩
    simp [rowValue,off]

private theorem subtotal_mem (T : Arcs V) (ok : OutOk T) (xs : List V) :
    subtotal w T xs ∈ sums w xs := by
  induction xs with
  | nil => simp [subtotal,sums]
  | cons x xs ih =>
    rw [sums]
    exact mem_image.mpr ⟨(rowValue w x (T x),subtotal w T xs),
      mem_product.mpr ⟨row_mem w x T ok,ih⟩,by simp [subtotal]⟩

variable [DecidableEq V]

private theorem realize_row (x : V) {a : ℤ} (ha : a ∈ choices w x) :
    ∃ f : V → Bool, (∀ y z, f y = true → f z = true → y = z) ∧ rowValue w x f = a := by
  unfold choices at ha
  rcases mem_insert.mp ha with rfl | h
  · exact ⟨fun _ => false,by simp,by simp [rowValue]⟩
  obtain ⟨y,_,rfl⟩ := mem_image.mp h
  refine ⟨fun z => decide (z = y),?_,?_⟩
  · intro i j hi hj
    exact (of_decide_eq_true hi).trans (of_decide_eq_true hj).symm
  · simp [rowValue]

private theorem realize_sum (xs : List V) (nd : xs.Nodup) {z : ℤ} (hz : z ∈ sums w xs) :
    ∃ T : Arcs V, OutOk T ∧ subtotal w T xs = z := by
  induction xs generalizing z with
  | nil =>
    have h : z = 0 := by simpa only [sums,mem_singleton] using hz
    exact ⟨noArcs,by simp [OutOk,noArcs],by simp [subtotal,h]⟩
  | cons x xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    rw [sums] at hz
    obtain ⟨⟨a,b⟩,h,rfl⟩ := mem_image.mp hz
    obtain ⟨ha,hb⟩ := mem_product.mp h
    obtain ⟨f,single,eq⟩ := realize_row w x ha
    obtain ⟨T,ok,sum⟩ := ih tail hb
    let U : Arcs V := fun i => if i = x then f else T i
    have same : subtotal w U xs = subtotal w T xs := by
      unfold subtotal
      apply congrArg List.sum
      apply List.map_congr_left
      intro i hi
      have ne : i ≠ x := fun e => fresh (e ▸ hi)
      rw [show U i = T i from if_neg ne]
    refine ⟨U,?_,?_⟩
    · intro i
      by_cases e : i = x
      · rw [show U i = f from if_pos e]
        exact single
      · rw [show U i = T i from if_neg e]
        exact ok i
    · simp only [subtotal,List.map_cons,List.sum_cons] at same sum ⊢
      rw [show U x = f from if_pos rfl,eq,same,sum]

end

variable {n : ℕ} (v : Weight (Fin n))

def sparse := sums v (List.finRange n)

private theorem subtotal_eq (T : Arcs (Fin n)) :
    subtotal v T (List.finRange n) = SignedDecisions.score v T := by
  have full : (List.finRange n).toFinset = univ := by ext x; simp
  rw [subtotal,← List.sum_toFinset (fun x => rowValue v x (T x)) (List.nodup_finRange n),full]
  simp only [SignedDecisions.score,arcsOf,sum_filter,sum_product,rowValue]

theorem mem_sparse (z : ℤ) :
    z ∈ sparse v ↔ ∃ T : Arcs (Fin n), OutOk T ∧ SignedDecisions.score v T = z := by
  constructor
  · intro hz
    obtain ⟨T,ok,h⟩ := realize_sum v _ (List.nodup_finRange n) hz
    exact ⟨T,ok,(subtotal_eq v T).symm.trans h⟩
  · rintro ⟨T,ok,rfl⟩
    rw [← subtotal_eq]
    exact subtotal_mem v T ok _

theorem sparse_span : Spans v (sparse v) :=
  fun T ok => (mem_sparse v _).mpr ⟨T,ok,rfl⟩

theorem sparse_le {H : Finset ℤ} (span : Spans v H) : sparse v ⊆ H := by
  intro z hz
  obtain ⟨T,ok,rfl⟩ := (mem_sparse v z).mp hz
  exact span T ok

variable (P : Poset)

def bySparse (w : Targets.Weights) (zs : List ℤ) (bits : Word) :=
  let f := Targets.signed P.code.N w
  histogram (compile (sparse f) P f zs) bits

theorem bySparse_eq (w : Targets.Weights) (zs : List ℤ) (bits : Word) :
    let f := Targets.signed P.code.N w
    (bySparse P w zs bits).map value =
      zs.map fun z => (fiber bit (family P f z) (decisions P bits)).card :=
  compiled_counts _ P (Targets.signed P.code.N w) (sparse_span _) zs bits

end HasseJump.CountProgram.Window
