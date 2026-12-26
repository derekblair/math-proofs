import URMClassProjection

/- A profile lists all distinct levels of a weak order from low to
high. Its true positions are the distinct live values in order.
List positions in a family are counted with multiplicity. -/
namespace URMSignedRank.Fiber
open Finset

abbrev Profile := List Bool
abbrev Family := List Profile

def Valid (n : ℕ) (xs : Family) := ∀ l ∈ xs, (pins l).length = n
def sign (l : Profile) := (-1 : ℤ)^free l
def totalSign (xs : Family) := (xs.map sign).sum

theorem total_cons (l : Profile) (xs : Family) :
    totalSign (l :: xs) = sign l + totalSign xs := by simp [totalSign]

theorem free_pins (l : Profile) : free l + (pins l).length = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => cases a <;> simp only [free,pins,List.length_cons] <;> omega

theorem pins_length (l : Profile) : pins l = List.replicate (pins l).length true := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases a with
    | false => exact ih
    | true =>
      change true :: pins l = List.replicate ((pins l).length + 1) true
      rw [List.replicate_succ,← ih]

theorem filter_size (A K : Finset ℕ) (h : K ⊆ A) :
    ((A.sort (· ≤ ·)).filter (fun i => decide (i ∈ K))).length = K.card := by
  have eq : ((A.sort (· ≤ ·)).filter (fun i => decide (i ∈ K))).toFinset = K := by
    ext i
    simp only [List.mem_toFinset,List.mem_filter,mem_sort,decide_eq_true_eq]
    exact ⟨And.right,fun hi => ⟨h hi,hi⟩⟩
  have nd : ((A.sort (· ≤ ·)).filter (fun i => decide (i ∈ K))).Nodup := by
    apply List.Nodup.filter
    apply Finset.sort_nodup
  rw [← List.toFinset_card_of_nodup nd,eq]

theorem pattern_sides (L R : Finset ℕ) :
    lefts (pattern L R) = List.replicate L.card true ∧
    rights (pattern L R) = List.replicate R.card true := by
  have ones (l : List ℕ) : l.map (fun _ => true) = List.replicate l.length true := by
    induction l with
    | nil => rfl
    | cons i l ih => rw [List.map_cons,List.length_cons,List.replicate_succ,ih]
  rw [← numeric_pattern,(directions _).1,(directions _).2,
    (numeric_sides L R).1,(numeric_sides L R).2,ones,ones,
    filter_size _ L subset_union_left,filter_size _ R subset_union_right]
  exact ⟨rfl,rfl⟩

/-- List the visibility decisions on the exposed values themselves. -/
def retained (A K : Finset ℕ) : Profile :=
  (A.sort (· ≤ ·)).map fun x => decide (x ∈ K)

theorem retained_size (A K : Finset ℕ) (sub : K ⊆ A) :
    (retained A K).length = A.card ∧ (pins (retained A K)).length = K.card := by
  have count (xs : List ℕ) :
      (pins (xs.map fun x => decide (x ∈ K))).length =
        (xs.filter fun x => decide (x ∈ K)).length := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      by_cases h : x ∈ K <;> simp [h,pins,ih]
  exact ⟨by simp [retained],(count _).trans (filter_size A K sub)⟩

/-- Replace the old visible positions in order. Hidden positions
stay in their original gaps, even between two newly hidden values. -/
def project : Profile → Profile → Profile
  | [], _ => []
  | false::l, v => false :: project l v
  | true::l, a::v => a :: project l v
  | true::l, [] => false :: project l []

theorem project_spec (l v : Profile) (h : (pins l).length = v.length) :
    (project l v).length = l.length ∧ pins (project l v) = pins v := by
  induction l generalizing v with
  | nil =>
    cases v <;> simp_all [pins,project]
  | cons a l ih =>
    cases a with
    | false =>
      obtain ⟨len,eq⟩ := ih v h
      simp [project,pins,len,eq]
    | true =>
      cases v with
      | nil => simp [pins] at h
      | cons b v =>
        obtain ⟨len,eq⟩ := ih v (Nat.succ.inj h)
        cases b <;> simp [project,pins,len,eq]

theorem project_sign (l v : Profile) (h : (pins l).length = v.length) :
    sign (project l v) = sign l * (-1 : ℤ)^(v.length - (pins v).length) := by
  obtain ⟨len,eq⟩ := project_spec l v h
  have x := free_pins l
  have y := free_pins (project l v)
  have z := free_pins v
  rw [len,eq] at y
  unfold sign
  rw [← pow_add]
  congr 1
  omega

def trim (A K : Finset ℕ) (xs : Family) := xs.map fun l => project l (retained A K)

theorem trim_spec (A K : Finset ℕ) (sub : K ⊆ A) (xs : Family) (fit : Valid A.card xs) :
    Valid K.card (trim A K xs) ∧
    totalSign (trim A K xs) = totalSign xs * (-1 : ℤ)^(A.card - K.card) := by
  obtain ⟨len,sz⟩ := retained_size A K sub
  induction xs with
  | nil => simp [Valid,trim,totalSign]
  | cons l xs ih =>
    have hl := (fit l (by simp)).trans len.symm
    obtain ⟨rest,eq⟩ := ih (fun i hi => fit i (List.mem_cons_of_mem _ hi))
    change Valid _ (project l (retained A K) :: trim A K xs) ∧ _
    constructor
    · intro i hi
      rcases List.mem_cons.mp hi with rfl|h
      · rw [(project_spec l _ hl).2,sz]
      · exact rest i h
    · change totalSign (project l (retained A K) :: trim A K xs) = _
      rw [total_cons,total_cons,project_sign _ _ hl,len,sz,eq,add_mul]

end URMSignedRank.Fiber
#print axioms URMSignedRank.Fiber.total_cons
#print axioms URMSignedRank.Fiber.free_pins
#print axioms URMSignedRank.Fiber.pins_length
#print axioms URMSignedRank.Fiber.filter_size
#print axioms URMSignedRank.Fiber.pattern_sides
#print axioms URMSignedRank.Fiber.retained_size
#print axioms URMSignedRank.Fiber.project_spec
#print axioms URMSignedRank.Fiber.project_sign
#print axioms URMSignedRank.Fiber.trim_spec
