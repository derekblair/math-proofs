import MathProofs.CubicGraceful.Graph

/-! One edge per positive difference. Only its lower endpoint is stored.
Radices 1, 2, ..., m give an unconditional decoder on natural numbers. -/
namespace CubicGraceful
open SimpleGraph Function

variable {m : ℕ}

/-- For difference i+1 the radix is m-i. Extract the corresponding digit. -/
def lower (code : ℕ) (i : Fin m) : ℕ :=
  (code / (m - (i.val + 1)).factorial) % (m - i.val)

def upper (code : ℕ) (i : Fin m) : ℕ := lower code i + (i.val + 1)

theorem endpoint_bounds (code : ℕ) (i : Fin m) :
    lower code i < upper code i ∧ upper code i ≤ m := by
  have h : lower code i < m - i.val :=
    Nat.mod_lt _ (by omega)
  unfold upper
  omega

/-- Only labels actually used as endpoints are vertices. -/
def Endpoint (m code : ℕ) :=
  {x : ℕ // ∃ i : Fin m, x = lower code i ∨ x = upper code i}

def left (code : ℕ) (i : Fin m) : Endpoint m code := ⟨lower code i,i,.inl rfl⟩
def right (code : ℕ) (i : Fin m) : Endpoint m code := ⟨upper code i,i,.inr rfl⟩

theorem left_ne_right (code : ℕ) (i : Fin m) : left code i ≠ right code i :=
  fun h => (endpoint_bounds code i).1.ne (congrArg Subtype.val h)

def decode (m code : ℕ) : SimpleGraph (Endpoint m code) where
  Adj x y := ∃ i : Fin m, s(x,y) = s(left code i,right code i)
  symm := by
    constructor
    rintro x y ⟨i,hi⟩
    exact ⟨i,Sym2.eq_swap.trans hi⟩
  loopless := by
    constructor
    rintro x ⟨i,hi⟩
    rcases Sym2.eq_iff.mp hi with ⟨a,b⟩ | ⟨a,b⟩
    · exact left_ne_right code i (a.symm.trans b)
    · exact left_ne_right code i (b.symm.trans a)

def decodedEdge (code : ℕ) (i : Fin m) : (decode m code).edgeSet :=
  ⟨s(left code i,right code i),(decode m code).mem_edgeSet.mpr ⟨i,rfl⟩⟩

theorem decodedEdge_onto (m code : ℕ) : Surjective (decodedEdge (m := m) code) := by
  rintro ⟨e,he⟩
  induction e using Sym2.inductionOn with
  | _ x y =>
    obtain ⟨i,hi⟩ := (decode m code).mem_edgeSet.mp he
    exact ⟨i,Subtype.ext hi.symm⟩

/-- There is no solver or table validity hypothesis. For every m and every
code the decoded graph has m edges and the vertex values are graceful. -/
theorem decode_labeling (m code : ℕ) :
    Nat.card (decode m code).edgeSet = m ∧ Labeling (decode m code) Subtype.val := by
  apply labeling_of_list Subtype.val_injective _ _ (decodedEdge_onto m code)
  · intro i
    change max (lower code i) (upper code i) - min (lower code i) (upper code i) = _
    have le := (endpoint_bounds code i).1.le
    rw [max_eq_right le, min_eq_left le, upper, Nat.add_sub_cancel_left]
  · rintro ⟨x,i,h⟩
    have b := endpoint_bounds code i
    rcases h with rfl | rfl
    · exact b.1.le.trans b.2
    · exact b.2

theorem decode_graceful (m code : ℕ) : Graceful (decode m code) :=
  ⟨_,(decode_labeling m code).2⟩

end CubicGraceful
