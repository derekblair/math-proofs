import URMPinnedChains

namespace URMSignedRank.Fiber
open Finset

/-- Visit each distinct code value once. Ties copy the same number
to both restrictions, including a shared bag value. -/
def numeric (L R : Finset ℕ) : Chain ℕ ℕ :=
  ((L ∪ R).sort (· ≤ ·)).map fun x =>
    if x ∈ L then (if x ∈ R then Level.tie x x else Level.left x) else Level.right x

theorem numeric_pattern (L R : Finset ℕ) : (numeric L R).map direction = pattern L R := by
  unfold numeric pattern
  rw [List.map_map]
  apply List.map_congr_left
  intro x _
  by_cases l : x ∈ L <;> by_cases r : x ∈ R <;> simp [l,r,direction]

theorem numeric_sides (L R : Finset ℕ) :
    restrictL (numeric L R) = ((L ∪ R).sort (· ≤ ·)).filter (fun i => decide (i ∈ L)) ∧
    restrictR (numeric L R) = ((L ∪ R).sort (· ≤ ·)).filter (fun i => decide (i ∈ R)) := by
  let label : ℕ → Level ℕ ℕ := fun i =>
    if i ∈ L then (if i ∈ R then Level.tie i i else Level.left i) else Level.right i
  have aux (xs : List ℕ) (sub : ∀ i ∈ xs, i ∈ L ∪ R) :
      restrictL (xs.map label) = xs.filter (fun i => decide (i ∈ L)) ∧
      restrictR (xs.map label) = xs.filter (fun i => decide (i ∈ R)) := by
    induction xs with
    | nil => exact ⟨rfl,rfl⟩
    | cons i xs ih =>
      obtain ⟨hl,hr⟩ := ih (fun j hj => sub j (List.mem_cons_of_mem i hj))
      have live := mem_union.mp (sub i (by simp))
      rw [List.map_cons]
      by_cases l : i ∈ L
      · by_cases r : i ∈ R <;> simp [label,l,r,restrictL,restrictR,hl,hr]
      · have r := live.resolve_left l
        simp [label,l,r,restrictL,restrictR,hl,hr]
  exact aux ((L ∪ R).sort (· ≤ ·)) (by simp)

theorem numeric_mem (L R : Finset ℕ) (x : ℕ) :
    (x ∈ restrictL (numeric L R) ↔ x ∈ L) ∧
    (x ∈ restrictR (numeric L R) ↔ x ∈ R) := by
  rw [(numeric_sides L R).1,(numeric_sides L R).2]
  simp only [List.mem_filter,mem_sort,mem_union,decide_eq_true_eq]
  tauto

theorem numeric_single (L : Finset ℕ) (x : ℕ) : restrictR (numeric L {x}) = [x] := by
  have nd : (restrictR (numeric L {x})).Nodup := by
    rw [(numeric_sides L {x}).2]
    apply List.Nodup.filter
    apply Finset.sort_nodup
  have mem (y : ℕ) : y ∈ restrictR (numeric L {x}) ↔ y = x :=
    (numeric_mem L {x} y).2.trans mem_singleton
  cases h : restrictR (numeric L {x}) with
  | nil => have := (mem x).mpr rfl; simp [h] at this
  | cons y ys =>
    rw [h,List.nodup_cons] at nd
    have eq := (mem y).mp (by simp [h])
    have nil : ys = [] := by
      cases ys with
      | nil => rfl
      | cons z zs =>
        have ez := (mem z).mp (by simp [h])
        exact (nd.1 (by simp [eq,ez])).elim
    rw [eq,nil]

end URMSignedRank.Fiber

namespace URMForestLift.Reduction.Summary.Bits
open Finset URMSignedRank.Fiber
variable {b n k m j : ℕ} {A B : Type}

namespace RowJoin
variable (s : Row b n m) (t : Row b k j) (c : ↥(orders s t))

def codeChain := numeric (leftValues s t c) (rightValues s t c)

/-- Matching the two numeric lists on the pins suffices. The output
sign is the scan's own projection factor, zero on rejection. -/
theorem code_mass (p : A → Option ℕ) (q : B → Option ℕ) (l : List A) (r : List B)
    (hl : l.filterMap p = restrictL (codeChain s t c))
    (hr : r.filterMap q = restrictR (codeChain s t c)) :
    let z := (combine s t c).elim 0 (fun e => e.2.2.2)
    ((weave l r).map (payment p q (codeChain s t c) z)).sum =
      (-1 : ℤ)^(free (l.map (sees p))) * (-1 : ℤ)^(free (r.map (sees q))) * z :=
  chain_mass _ _ _ _ _ _ hl hr

end RowJoin

namespace Introduce
variable (s : Row b n m) (c : ↥(cells s))

def oldValues := univ.image fun i : Pins s.1 (Fin m) => (c.val (expose s.1 some i)).val
def newValue := (c.val (.inr none)).val
def codeChain := numeric (oldValues s c) {newValue s c}

theorem exposed :
    oldValues s c ∪ {newValue s c} = univ.image (fun i => (c.val i).val) := by
  ext z
  simp only [oldValues,newValue,mem_union,mem_singleton,mem_image,mem_univ,true_and]
  constructor
  · rintro (⟨i,h⟩|h)
    · exact ⟨expose s.1 some i,h⟩
    · exact ⟨.inr none,h.symm⟩
  · rintro ⟨i,h⟩
    rcases i with x|a
    · exact .inl ⟨.inl x,h⟩
    · cases a with
      | none => exact .inr h.symm
      | some e => exact .inl ⟨.inr e,h⟩

/-- Insertion is the same pushforward with a fully visible right
chain. No loss sign accrues, even on a tie with a hidden old level. -/
theorem code_mass (p : A → Option ℕ) (l : List A)
    (hl : l.filterMap p = restrictL (codeChain s c)) :
    ((weave l [newValue s c]).map (payment p some (codeChain s c) 1)).sum =
      (-1 : ℤ)^(free (l.map (sees p))) := by
  have hr : [newValue s c].filterMap some = restrictR (codeChain s c) :=
    (numeric_single (oldValues s c) (newValue s c)).symm
  rw [chain_mass _ _ _ _ _ _ hl hr]
  simp [sees,free]

end Introduce
end URMForestLift.Reduction.Summary.Bits
#print axioms URMSignedRank.Fiber.numeric_pattern
#print axioms URMSignedRank.Fiber.numeric_sides
#print axioms URMSignedRank.Fiber.numeric_mem
#print axioms URMSignedRank.Fiber.numeric_single
#print axioms URMForestLift.Reduction.Summary.Bits.RowJoin.code_mass
#print axioms URMForestLift.Reduction.Summary.Bits.Introduce.exposed
#print axioms URMForestLift.Reduction.Summary.Bits.Introduce.code_mass
