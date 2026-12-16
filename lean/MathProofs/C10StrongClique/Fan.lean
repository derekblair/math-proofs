import MathProofs.C10StrongClique.Profile

/-! A clique of matched centers and its distinct selected spokes. -/

namespace C10Profile

variable {V : Type} {G H : SimpleGraph V} {k : ℕ}

structure Fan (G H : SimpleGraph V) (k : ℕ) where
  c : Fin k ↪ V
  l : Fin k ↪ V
  sep : ∀ i j, c i ≠ l j
  clique : ∀ i j, i ≠ j → G.Adj (c i) (c j)
  spoke : ∀ i, H.Adj (c i) (l i)

namespace Fan

variable (F : Fan G H k)

def Out (x : V) := ∀ i, x ≠ F.c i
def Wide (x : V) := ∃ i j, i ≠ j ∧ G.Adj x (F.c i) ∧ G.Adj x (F.c j)
def Touch (x : V) := ∃ i, G.Adj x (F.c i)
def Full (x : V) := ∀ i, G.Adj x (F.c i)

theorem leaf_out (i : Fin k) : F.Out (F.l i) := fun j => (F.sep j i).symm

theorem ring (free : Free G) (v : Fin 10 → V)
    (inj : Function.Injective v) (adj : ∀ i : Fin 10, G.Adj (v i) (v (i+1))) : False := by
  apply free
  apply (SimpleGraph.cycleGraph_isContained_iff (by decide : 2 < 10)).mp
  refine ⟨⟨v, ?_⟩, inj⟩
  intro x y h
  rcases SimpleGraph.cycleGraph_adj.mp h with h | h
  · have e : x = y + 1 := by simpa [add_comm] using (sub_eq_iff_eq_add.mp h)
    rw [e]
    exact (adj y).symm
  · have e : y = x + 1 := by simpa [add_comm] using (sub_eq_iff_eq_add.mp h)
    rw [e]
    exact adj x

private theorem place (a b i j : Fin k) (hab : a ≠ b) (hij : i ≠ j) :
    ∃ p : Equiv.Perm (Fin k), p a = i ∧ p b = j := by
  let f := Equiv.swap a i
  let t := f.symm j
  have hf : f a = i := Equiv.swap_apply_left a i
  have h : t ≠ a := by
    intro ht
    have he : j = f a := by change f.symm j = a at ht; simpa using congrArg f ht
    exact hij (hf.symm.trans he.symm)
  refine ⟨(Equiv.swap b t).trans f, ?_, ?_⟩
  · change f (Equiv.swap b t a) = i
    rw [Equiv.swap_apply_of_ne_of_ne hab h.symm, hf]
  · change f (Equiv.swap b t b) = j
    rw [Equiv.swap_apply_left]
    exact f.apply_symm_apply j

private theorem cons_inj {n : ℕ} (x : V) {f : Fin n → V} (hx : ∀ i, x ≠ f i)
    (hf : Function.Injective f) : Function.Injective (Fin.cons x f : Fin (n+1) → V) :=
  Fin.cons_injective_of_injective (fun ⟨i,h⟩ => hx i h.symm) hf

/-- A path with three exterior vertices between distinct centers
would close along a path through seven clique vertices. -/
theorem detour4 (free : Free G) (hk : 7 ≤ k) {x y z : V}
    (ox : F.Out x) (oy : F.Out y) (oz : F.Out z)
    (xy : G.Adj x y) (yz : G.Adj y z) (xz : x ≠ z)
    {i j} (xi : G.Adj x (F.c i)) (zj : G.Adj z (F.c j)) : i = j := by
  by_contra ne
  let s (a : Fin 7) := Fin.castLE hk a
  obtain ⟨p,h0,h6⟩ := place (s 0) (s 6) j i (by intro e; exact (by decide : (0 : ℕ) ≠ 6) (congrArg (@Fin.val k) e)) (Ne.symm ne)
  let w (a : Fin 7) := F.c (p (s a))
  have iw : Function.Injective w := fun a b h => Fin.ext
    (congrArg (@Fin.val k) (p.injective (F.c.injective h)))
  have path (a b : Fin 7) (h : a ≠ b) : G.Adj (w a) (w b) :=
    F.clique _ _ (fun e => h (iw (congrArg F.c e)))
  let v : Fin 10 → V := Fin.cons x (Fin.cons y (Fin.cons z w))
  have inj : Function.Injective v := by
    apply cons_inj x
    · intro t
      cases t using Fin.cases with
      | zero => exact xy.ne
      | succ t =>
        rw [Fin.cons_succ]
        cases t using Fin.cases with
        | zero => exact xz
        | succ t => rw [Fin.cons_succ]; exact ox _
    apply cons_inj y
    · intro t
      cases t using Fin.cases with
      | zero => exact yz.ne
      | succ t => rw [Fin.cons_succ]; exact oy _
    exact cons_inj z (fun _ => oz _) iw
  apply ring free v inj
  intro t
  fin_cases t
  · exact xy
  · exact yz
  · change G.Adj z (F.c (p (s 0)))
    rw [h0]; exact zj
  · exact path 0 1 (by decide)
  · exact path 1 2 (by decide)
  · exact path 2 3 (by decide)
  · exact path 3 4 (by decide)
  · exact path 4 5 (by decide)
  · exact path 5 6 (by decide)
  · change G.Adj (F.c (p (s 6))) x
    rw [h6]; exact xi.symm

theorem detour3 (F : Fan G H 8) (free : Free G) {x y : V}
    (ox : F.Out x) (oy : F.Out y) (xy : G.Adj x y)
    {i j} (xi : G.Adj x (F.c i)) (yj : G.Adj y (F.c j)) : i = j := by
  by_contra ne
  obtain ⟨p,h0,h7⟩ := place 0 7 j i (by decide) (Ne.symm ne)
  let w (a : Fin 8) := F.c (p a)
  have iw : Function.Injective w := F.c.injective.comp p.injective
  have path (a b : Fin 8) (h : a ≠ b) : G.Adj (w a) (w b) :=
    F.clique _ _ (fun e => h (iw (congrArg F.c e)))
  let v : Fin 10 → V := Fin.cons x (Fin.cons y w)
  have inj : Function.Injective v := by
    apply cons_inj x
    · intro t
      cases t using Fin.cases with
      | zero => exact xy.ne
      | succ t => rw [Fin.cons_succ]; exact ox _
    exact cons_inj y (fun _ => oy _) iw
  apply ring free v inj
  intro t
  fin_cases t
  · exact xy
  · change G.Adj y (F.c (p 0))
    rw [h0]; exact yj
  · exact path 0 1 (by decide)
  · exact path 1 2 (by decide)
  · exact path 2 3 (by decide)
  · exact path 3 4 (by decide)
  · exact path 4 5 (by decide)
  · exact path 5 6 (by decide)
  · exact path 6 7 (by decide)
  · change G.Adj (F.c (p 7)) x
    rw [h7]; exact xi.symm

theorem no_fork (free : Free G) (hk : 7 ≤ k) {x y z : V}
    (ox : F.Out x) (oy : F.Out y) (oz : F.Out z)
    (xy : G.Adj x y) (yz : G.Adj y z) (xz : x ≠ z)
    (wx : F.Wide x) : ¬ F.Touch z := by
  obtain ⟨i,j,ne,xi,xj⟩ := wx
  rintro ⟨a,za⟩
  exact ne ((F.detour4 free hk ox oy oz xy yz xz xi za).trans
    (F.detour4 free hk ox oy oz xy yz xz xj za).symm)

end Fan
end C10Profile
