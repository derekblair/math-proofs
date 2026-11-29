import C8ActualContactMask

namespace C8Skeleton.ContactMask

variable {k : ℕ} {V : Type*} {G H : SimpleGraph V}

theorem forced_cross {x y : V} (xy : x ≠ y)
    (c : Fin (2*k) ↪ V) (offx : ∀ i, x ≠ c i) (offy : ∀ i, y ≠ c i)
    {a b : Fin (2*k)} (ab : a ≠ b)
    (ex : H.Adj (c a) x) (ey : H.Adj (c b) y)
    (non : ¬ G.Adj (c a) (c b)) (ncx : ¬ G.Adj x (c b))
    (ncy : ¬ G.Adj (c a) y) (strong : StrongEdges G H) : G.Adj x y := by
  rcases strong ex ey with h | h | h | h | h | h | h | h
  · exact (ab (c.injective h)).elim
  · exact (offy _ h.symm).elim
  · exact (offx _ h).elim
  · exact (xy h).elim
  · exact (non h).elim
  · exact (ncy h).elim
  · exact (ncx h).elim
  · exact h

theorem grow_bits {v : Nat → V} {n : Nat} (g : Graph) (es : List EdgeIndex)
    (base : AmbientBits G v n g) (mapped : ∀ e ∈ es, G.Adj (v e.1) (v e.2)) :
    AmbientBits G v n (es.foldl addEdge g) := by
  induction es generalizing g with
  | nil => exact base
  | cons e es ih =>
    simp only [List.foldl_cons]
    exact ih (addEdge g e) (base.extend e (mapped e (by simp)))
      (fun f hf => mapped f (by simp [hf]))

def twoOutsideGraph (g : Graph) (s t : List (Fin (2*k))) (bridge : Bool) : Graph :=
  let es := s.map (fun i => (2*k, i.val)) ++ t.map (fun i => (2*k+1, i.val))
  (if bridge then (2*k,2*k+1) :: es else es).foldl addEdge (g ++ [0,0])

theorem two_outside_no_cycle {g : Graph} (len : g.length = 2*k)
    (high : ∀ i : Fin (2*k), adj g i.val (2*k) = false ∧ adj g i.val (2*k+1) = false)
    (c : Fin (2*k) ↪ V) (x y : V) (xy : x ≠ y)
    (offx : ∀ i, x ≠ c i) (offy : ∀ i, y ≠ c i)
    (amb : ∀ i j : Fin (2*k), adj g i.val j.val = true ↔ G.Adj (c i) (c j))
    (s t : List (Fin (2*k))) (hs : ∀ i ∈ s, G.Adj x (c i))
    (ht : ∀ i ∈ t, G.Adj y (c i)) (bridge : Bool)
    (hbridge : bridge = true → G.Adj x y)
    (free : ¬ ∃ z : V, ∃ p : G.Walk z z, p.IsCycle ∧ p.length = 8) :
    admissible (twoOutsideGraph g s t bridge) := by
  let lab (i : Nat) : V := if hi : i < 2*k then c ⟨i,hi⟩ else if i = 2*k then x else y
  have atx : lab (2*k) = x := by simp [lab]
  have aty : lab (2*k+1) = y := by simp [lab]
  have core (i : Fin (2*k)) : lab i.val = c i := by simp [lab,i.isLt]
  have out (i : Nat) (hi : ¬ i < 2*k) (hj : i < 2*k+2) :
      (i = 2*k ∧ lab i = x) ∨ (i = 2*k+1 ∧ lab i = y) := by
    by_cases he : i = 2*k
    · exact Or.inl ⟨he, by rw [he]; exact atx⟩
    · have hh : i = 2*k+1 := by omega
      exact Or.inr ⟨hh, by rw [hh]; exact aty⟩
  have inj : InjectiveOnPrefix lab (2*k+2) := by
    intro i j hi hj eq
    by_cases pi : i < 2*k <;> by_cases pj : j < 2*k
    · rw [core ⟨i,pi⟩, core ⟨j,pj⟩] at eq
      exact congrArg Fin.val (c.injective eq)
    · rw [core ⟨i,pi⟩] at eq
      rcases out j pj hj with ⟨_,h⟩ | ⟨_,h⟩
      · exact (offx ⟨i,pi⟩ (h.symm.trans eq.symm)).elim
      · exact (offy ⟨i,pi⟩ (h.symm.trans eq.symm)).elim
    · rw [core ⟨j,pj⟩] at eq
      rcases out i pi hi with ⟨_,h⟩ | ⟨_,h⟩
      · exact (offx ⟨j,pj⟩ (h.symm.trans eq)).elim
      · exact (offy ⟨j,pj⟩ (h.symm.trans eq)).elim
    · rcases out i pi hi with ⟨a,b⟩ | ⟨a,b⟩ <;>
        rcases out j pj hj with ⟨d,e⟩ | ⟨d,e⟩
      · exact a.trans d.symm
      · exact (xy (b.symm.trans (eq.trans e))).elim
      · exact (xy (e.symm.trans (eq.symm.trans b))).elim
      · exact a.trans d.symm
  have base : AmbientBits G lab (2*k+2) (g ++ [0,0]) := by
    refine ⟨by simp [len], ?_⟩
    intro i j hi hj e
    by_cases pi : i < 2*k
    · have row : (g ++ [0,0])[i]! = g[i]! := row_append_old g i (by omega)
      have old : adj g i j = true := by simpa only [adj,row] using e
      by_cases pj : j < 2*k
      · rw [core ⟨i,pi⟩, core ⟨j,pj⟩]
        exact (amb ⟨i,pi⟩ ⟨j,pj⟩).1 old
      · rcases out j pj hj with ⟨rfl,_⟩ | ⟨rfl,_⟩
        · rw [(high ⟨i,pi⟩).1] at old
          contradiction
        · rw [(high ⟨i,pi⟩).2] at old
          contradiction
    · have row : (g ++ [0,0])[i]! = 0 := row_append_zero g i (by omega) (by omega)
      simp [adj,row] at e
  let ls := s.map (fun i => (2*k,i.val)) ++ t.map (fun i => (2*k+1,i.val))
  have mapped : ∀ e ∈ ls, G.Adj (lab e.1) (lab e.2) := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
      simpa only [atx,core] using hs i hi
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
      simpa only [aty,core] using ht i hi
  have all : ∀ e ∈ (if bridge then (2*k,2*k+1) :: ls else ls),
      G.Adj (lab e.1) (lab e.2) := by
    by_cases b : bridge = true
    · intro e he
      simp only [if_pos b, List.mem_cons] at he
      rcases he with rfl | he
      · simp only [atx,aty]
        exact hbridge b
      · exact mapped e he
    · simpa only [if_neg b] using mapped
  exact (grow_bits _ _ base all).cycle_free inj free

#print axioms forced_cross
#print axioms two_outside_no_cycle
end C8Skeleton.ContactMask
