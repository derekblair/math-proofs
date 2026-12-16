import MathProofs.Kirkman27.Translate

namespace Kirkman27

theorem withFirst {p : Board} {s i l : Nat} (hs : Cover p s)
    (hi : Hit s i) (hl : ∀ j, Hit s j → l ≤ j)
    (pool : Nat) (filter : Nat → Nat) :
    State s pool filter (erase (erase p.live (low l)) (p.clash i))
      (one i) (pool &&& filter i) := by
  have h : State s pool filter (erase p.live (low l)) 0 pool := by
    refine ⟨(initial hs pool filter).part, ?_, (initial hs pool filter).pass⟩
    exact fun j hj => .inr (keep (hs.valid j hj) fun e => Nat.not_le_of_gt (hit_low.mp e) (hl j hj))
  simpa using h.next hs hi

namespace Cyclic

def tryRow (t : Index) (i z : Nat) :=
  let g := t.grid
  walk g.p g.ok (fun b c w => kill g b 12 c w) 12 z
    (erase (erase g.p.live (low i)) (g.p.clash i))
    (one i) (g.p.live &&& g.ok i)

def Cleared (t : Index) (q : Shift) (l r : Nat) :=
  ∀ i, l ≤ i → i < r → q.row i < i ∨ ∃ z, tryRow t i z = true

theorem join {t : Index} {q : Shift} {l m r : Nat} (a : Cleared t q l m)
    (b : Cleared t q m r) : Cleared t q l r := by
  intro i hi hr
  exact if h : i < m then a i hi h else b i (by omega) hr

def spanTest (t : Index) (q : Shift) (l n : Nat) (z : Nat → Nat) :=
  allBelow (fun k => q.row (l+k) < l+k || tryRow t (l+k) (z k)) n

theorem span {t : Index} {q : Shift} {l n : Nat} {z : Nat → Nat}
    (h : spanTest t q l n z = true) : Cleared t q l (l+n) := by
  intro i hi hr
  have e := allBelow_get h (i-l) (by omega)
  simp only [Bool.or_eq_true, decide_eq_true_eq, Nat.add_sub_of_le hi] at e
  exact e.imp_right fun h' => ⟨_,h'⟩

theorem exclusion {t : Index} {q : Shift} (sym : Symmetric t q = true)
    (cert : Cleared t q 0 t.n) (s u : Nat) (h : Line t.grid s u) : False := by
  obtain ⟨i,hi,h0⟩ := h.base.total 0 (by change 0 < 117; decide)
  clear h0
  induction i using Nat.strongRecOn generalizing s u with
  | ind i ih =>
    by_cases lo : ∃ j, Hit s j ∧ j < i
    · obtain ⟨j,hj,hlt⟩ := lo
      exact ih j hlt s u h hj
    have m : ∀ j, Hit s j → i ≤ j := fun j hj =>
      Nat.le_of_not_lt fun hj' => lo ⟨j,hj,hj'⟩
    have v := hit_low.mp (h.base.valid i hi)
    rcases cert i (Nat.zero_le i) v with lt|⟨z,hz⟩
    · exact ih _ lt _ _ (translate sym h) (hit_image.mpr ⟨i,v,hi,rfl⟩)
    obtain ⟨c,w,hc,hw⟩ := walk_sound h.base (withFirst h.base hi m t.grid.p.live t.grid.ok)
      (accept := fun b a z' => kill t.grid b 12 a z') hz
    exact kill_sound h (fun j hj => hc j (h.valid j hj) (fun k hk => h.cross k hk j hj)) hw

end Cyclic
end Kirkman27
