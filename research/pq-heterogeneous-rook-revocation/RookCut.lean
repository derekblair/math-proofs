import Mathlib.Data.Finset.Card
set_option autoImplicit false

namespace RookRevocation

def Rook {Row Col : Type*} (G : Finset (Row × Col)) : Prop :=
  Set.InjOn Prod.fst (↑G : Set (Row × Col)) ∧
    Set.InjOn Prod.snd (↑G : Set (Row × Col))

theorem addUnused {Row Col : Type*} [DecidableEq Row] [DecidableEq Col]
    (M : Finset (Row × Col)) (hM : Rook M) (r : Row) (c : Col)
    (hr : ∀ e ∈ M, e.1 ≠ r) (hc : ∀ e ∈ M, e.2 ≠ c) :
    Rook (insert (r,c) M) ∧ (insert (r,c) M).card = M.card + 1 := by
  have hout : (r,c) ∉ M := fun e => hr (r,c) e rfl
  refine ⟨⟨?_,?_⟩, Finset.card_insert_of_notMem hout⟩
  · intro a ha b hb h
    change a ∈ insert (r,c) M at ha
    change b ∈ insert (r,c) M at hb
    rcases Finset.mem_insert.mp ha with rfl | ha
    · rcases Finset.mem_insert.mp hb with rfl | hb
      · rfl
      · exact False.elim (hr b hb h.symm)
    · rcases Finset.mem_insert.mp hb with rfl | hb
      · exact False.elim (hr a ha h)
      · exact hM.1 ha hb h
  · intro a ha b hb h
    change a ∈ insert (r,c) M at ha
    change b ∈ insert (r,c) M at hb
    rcases Finset.mem_insert.mp ha with rfl | ha
    · rcases Finset.mem_insert.mp hb with rfl | hb
      · rfl
      · exact False.elim (hc b hb h.symm)
    · rcases Finset.mem_insert.mp hb with rfl | hb
      · exact False.elim (hc a ha h)
      · exact hM.2 ha hb h

/-- If every recovered position is on one allowed row/column or in the
finite spill set, then a rook quorum is bounded by the combined cut. -/
theorem rookLineCut {Row Col : Type*} [DecidableEq Row] [DecidableEq Col]
    (G E : Finset (Row × Col)) (R : Finset Row) (C : Finset Col)
    (hG : Rook G) (h : ∀ x ∈ G, x.1 ∈ R ∨ x.2 ∈ C ∨ x ∈ E) :
    G.card ≤ R.card + C.card + E.card := by
  let X := G.filter (fun z : Row × Col => z.1 ∈ R)
  let Y := G.filter (fun z : Row × Col => z.2 ∈ C)
  have hx : X.card ≤ R.card := by
    apply Finset.card_le_card_of_injOn Prod.fst
    · intro e he
      exact (Finset.mem_filter.mp he).2
    · intro a ha b hb eq
      exact hG.1 (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 eq
  have hy : Y.card ≤ C.card := by
    apply Finset.card_le_card_of_injOn Prod.snd
    · intro e he
      exact (Finset.mem_filter.mp he).2
    · intro a ha b hb eq
      exact hG.2 (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 eq
  have hh : G ⊆ (X ∪ Y) ∪ E := by
    intro x hx
    rcases h x hx with a | a | a
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
        (Or.inl (Finset.mem_filter.mpr ⟨hx,a⟩))))
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
        (Or.inr (Finset.mem_filter.mpr ⟨hx,a⟩))))
    · exact Finset.mem_union.mpr (Or.inr a)
  exact (Finset.card_le_card hh).trans
    ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right ((Finset.card_union_le _ _).trans
        (Nat.add_le_add hx hy)) _))

theorem soloScalars (q b t s : Nat) :
    (∃ g k : Nat, g = k+b+t+s+1 ∧ b ≤ k ∧ g+b ≤ q) ↔
      3*b+t+s+1 ≤ q := by
  constructor
  · rintro ⟨g,k,h,hk,hg⟩
    omega
  · intro h
    exact ⟨2*b+t+s+1,b,by omega,by omega,by omega⟩

theorem workedExample :
    let q := 8; let b := 1; let t := 0; let s := 1; let g := 7
    let k := g-b-t-s-1
    let ack := q*(q-k)
    k = 4 ∧ ack = 32 ∧ q*q+q*b+s+1-ack = 42 ∧
      q*q+q*b+s+1-g > q*q-q*b := by decide

#print axioms addUnused
#print axioms rookLineCut
#print axioms soloScalars
#print axioms workedExample
end RookRevocation
