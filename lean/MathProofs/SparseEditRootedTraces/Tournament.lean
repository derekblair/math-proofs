import MathProofs.SparseEditRootedTraces.Update

/-! A disagreement tournament replaces the compressed trie. A match consults
the observed graph at most once. Incorrect contestants need no regularity. -/
namespace SparseEdit
open Finset
noncomputable section
variable {V : Type*} [LinearOrder V] [Fintype V] {H : ℕ}

abbrev Profile (V : Type*) (H : ℕ) := V → Fin H → ℤ

def actual (G : Graph V) (H : ℕ) : Profile V H := fun x t => rooted G x t.val

def proposal (G B : Graph V) (r : V) (H : ℕ) : Profile V H :=
  fun x t => predict G B r x t.val

omit [LinearOrder V] in
section
/-- Search order is immaterial. Only the selected coordinate of truth is evaluated. -/
def duel (truth f g : Profile V H) : Profile V H × List V :=
  match univ.toList.find? (fun x => decide (f x ≠ g x)) with
  | none => (f, [])
  | some x => (if f x = truth x then f else g, [x])

theorem duel_cost (truth f g : Profile V H) : (duel truth f g).2.length ≤ 1 := by
  unfold duel
  split <;> simp

theorem duel_exact (truth f g : Profile V H) (h : f = truth ∨ g = truth) :
    (duel truth f g).1 = truth := by
  unfold duel
  split
  next hn =>
    have he : f = g := by
      funext x
      have hx := List.find?_eq_none.mp hn x (mem_toList.mpr (mem_univ _))
      simpa using hx
    exact h.elim id (he.trans ·)
  next x hx =>
    have hd : f x ≠ g x := by simpa using List.find?_some hx
    rcases h with rfl | rfl <;> simp_all

def play (truth f : Profile V H) : List (Profile V H) → Profile V H × List V
  | [] => (f, [])
  | g :: gs =>
    let m := duel truth f g
    let rest := play truth m.1 gs
    (rest.1, m.2 ++ rest.2)

theorem play_cost (truth f : Profile V H) (gs : List (Profile V H)) :
    (play truth f gs).2.length ≤ gs.length := by
  induction gs generalizing f with
  | nil => simp [play]
  | cons g gs ih =>
    simp only [play, List.length_append, List.length_cons]
    have := duel_cost truth f g
    have := ih (duel truth f g).1
    omega

theorem play_exact (truth f : Profile V H) (gs : List (Profile V H))
    (h : truth ∈ f :: gs) : (play truth f gs).1 = truth := by
  induction gs generalizing f with
  | nil => simpa [play, eq_comm] using h
  | cons g gs ih =>
    rw [play]
    apply ih
    simp only [List.mem_cons] at h ⊢
    rcases h with h | h | h
    · exact Or.inl (duel_exact _ _ _ (.inl h.symm)).symm
    · exact Or.inl (duel_exact _ _ _ (.inr h.symm)).symm
    · exact Or.inr h

end

/-- The base reference r can be *any* label. The second component is the probe log. -/
def solve (G : Graph V) (r : V) (H : ℕ) (bs : List (Graph V)) : Profile V H × List V :=
  match bs.map (fun B => proposal G B r H) with
  | [] => (fun _ _ => 0, [])
  | f :: gs => play (actual G H) f gs

theorem solve_cost (G : Graph V) (r : V) (H : ℕ) (bs : List (Graph V)) :
    (solve G r H bs).2.length ≤ bs.length - 1 := by
  cases bs with
  | nil => simp [solve]
  | cons B bs =>
    simp only [solve, List.map_cons, List.length_cons, Nat.add_sub_cancel]
    exact (play_cost ..).trans (by rw [List.length_map])

theorem solve_exact {G B : Graph V} (r : V) (H : ℕ) {bs : List (Graph V)}
    (hb : Transitive B) (hm : B ∈ bs) : (solve G r H bs).1 = actual G H := by
  have hp : proposal G B r H = actual G H := by
    funext x t
    exact predict_exact hb r x t.val
  have hw : actual G H ∈ bs.map (fun X => proposal G X r H) :=
    List.mem_map.mpr ⟨B, hm, hp⟩
  unfold solve
  split
  next he => rw [he] at hw; contradiction
  next he => rw [he] at hw; exact play_exact _ _ _ hw

end
end SparseEdit
