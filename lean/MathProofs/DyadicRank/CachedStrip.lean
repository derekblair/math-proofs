import MathProofs.DyadicRank.Coefficient

/-! Read a stored integer projection in any field. The identifiers
refer to the original filtered rows, whose support is still resident
even after both children and both directions have been allocated. -/
noncomputable section
namespace DyadicRank.Cache
open Arena Route Hier Sparse Finset
variable {n : ℕ} {N : Input n} {xs ys : List (Fin n)} {h : Heap n} {p : ℕ}

def indicator (h : Heap n) (p : ℕ) (xs : List (Fin n)) (i : xs.toFinset) (y : Fin n) : ℤ :=
  if test h (get h p i.val).2 y then 1 else 0

theorem indicator_eq (t : Index h p (panel N xs ys).1) :
    indicator h p xs = fun i y => binary (support N xs.toFinset ys.toFinset) i y := by
  funext i y
  obtain ⟨hg,he⟩ := panel_spec N xs ys i.val (List.mem_toFinset.mp i.property)
  have hm : test h (get h p i.val).2 y = true ↔ y ∈ support N xs.toFinset ys.toFinset i := by
    rw [(t.spec i.val).seen,hg.2,← List.mem_toFinset,he]
    rfl
  simp only [indicator,binary,Matrix.of_apply,hm]

def board (h : Heap n) (p : ℕ) (xs : List (Fin n)) :=
  project n (grab (shared n) h p xs)

theorem board_eq (t : Index h p (panel N xs ys).1) :
    let b := board h p xs
    let R := support N xs.toFinset ys.toFinset
    keys b.ids = (plan R (listing xs.toFinset)).ids ∧
      readInt b.divisor = (gram R (keys b.ids)).det ∧
      readInts xs.toFinset (keys b.ids) b.coeffs = table R (keys b.ids) :=
  ⟨grab_ids t,project_eq _ _ (grab_matrix t _)⟩

theorem divisor_eq (t : Index h p (panel N xs ys).1) :
    readInt (board h p xs).divisor = denominator N xs.toFinset ys.toFinset := by
  obtain ⟨hs,hd,_⟩ := board_eq t
  rw [hd,hs]
  rfl

variable (K : Type) [Field K]

def render (s : Finset (Fin n)) (u : Finset s) (m : Matrix s u ℤ) (D : ℤ)
    (row : s → Fin n → ℤ) : Strip (Fin n) K :=
  (univ : Finset u).toList.map fun i =>
    (fun x => if h : x ∈ s then (m ⟨x,h⟩ i : K) / D else 0,
     fun y => (row i.val y : K))

def load (h : Heap n) (p : ℕ) (xs : List (Fin n)) (b : Board n xs.toFinset) :=
  render K xs.toFinset (keys b.ids) (readInts _ _ b.coeffs) (readInt b.divisor)
    (indicator h p xs)

theorem load_eq (t : Index h p (panel N xs ys).1) :
    load K h p xs (board h p xs) = asStrip K N xs.toFinset ys.toFinset := by
  obtain ⟨hs,hd,hm⟩ := board_eq t
  rw [load,hd,hm,hs,indicator_eq t]
  rfl

end DyadicRank.Cache
