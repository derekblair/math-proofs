import MathProofs.Erdos151.RamseyMaximalRows

/-! Enumerate independent sets, optionally requiring domination, from adjacency masks.
Only the numbering of the graph is an input. The search carries both
the selected vertices and the union of their closed neighborhoods. -/
open Finset
namespace Erdos151.ActiveCuts.RowMasks

/-- Visit the indices below k in descending order. At a leaf retain
only dominating sets when maxOnly is true. Each output records a mask and its cardinality. -/
def walk (maxOnly : Bool) (g : List ℕ) : ℕ → ℕ → ℕ → ℕ → List (ℕ × ℕ)
  | 0, a, b, s =>
    if maxOnly = true → (List.range g.length).all b.testBit = true then [(a,s)] else []
  | k+1, a, b, s =>
    walk maxOnly g k a b s ++
      if b.testBit k then [] else
        walk maxOnly g k (a ||| 2^k) ((b ||| 2^k) ||| g.getD k 0) (s+1)

def rows (g : List ℕ) := walk true g g.length 0 0 0

def allRows (g : List ℕ) := walk false g g.length 0 0 0

noncomputable section
open scoped Classical
variable {V : Type*} {G : SimpleGraph V} {Q I J : Finset V} {f : ℕ → V}
  {g : List ℕ} {n k a b s : ℕ}

structure Layout (G : SimpleGraph V) (Q : Finset V) (g : List ℕ) (f : ℕ → V) : Prop where
  point : ∀ i < g.length, f i ∈ Q
  onto : ∀ x ∈ Q, ∃ i < g.length, f i = x
  inj : ∀ i < g.length, ∀ j < g.length, f i = f j → i = j
  edge : ∀ i < g.length, ∀ j < g.length, (g.getD i 0).testBit j = true ↔ G.Adj (f i) (f j)

def Codes (f : ℕ → V) (n a : ℕ) (I : Finset V) : Prop :=
  ∀ i < n, a.testBit i = true ↔ f i ∈ I

structure State (G : SimpleGraph V) (Q : Finset V) (f : ℕ → V)
    (n k a b s : ℕ) (I : Finset V) : Prop where
  sub : I ⊆ Q
  ind : Independent G I
  size : I.card = s
  fresh : ∀ i < k, f i ∉ I
  bits : Codes f n a I
  blocked : ∀ i < n, b.testBit i = true ↔ f i ∈ I ∨ ∃ x ∈ I, G.Adj (f i) x

theorem initial (G : SimpleGraph V) (Q : Finset V) (f : ℕ → V) (n : ℕ) :
    State G Q f n n 0 0 0 ∅ := by
  refine ⟨empty_subset _,?_,rfl,?_,?_,?_⟩
  · intro x y i
    exact (notMem_empty _ i).elim
  · exact fun _ _ => notMem_empty _
  · simp [Codes]
  · simp

theorem State.skip (h : State G Q f n (k+1) a b s I) : State G Q f n k a b s I :=
  ⟨h.sub,h.ind,h.size,fun i t => h.fresh i (by omega),h.bits,h.blocked⟩

theorem State.take (h : State G Q f g.length (k+1) a b s I) (r : Layout G Q g f)
    (lt : k < g.length) (free : b.testBit k ≠ true) :
    State G Q f g.length k (a ||| 2^k) ((b ||| 2^k) ||| g.getD k 0) (s+1) (insert (f k) I) := by
  have ne (i) (u : i < g.length) : f i = f k ↔ k = i :=
    ⟨fun e => r.inj k lt i u e.symm,by rintro rfl; rfl⟩
  refine ⟨insert_subset (r.point k lt) h.sub, h.ind.insert_of ?_,?_,?_,?_,?_⟩
  · exact fun x m e => free ((h.blocked k lt).mpr (.inr ⟨x,m,e⟩))
  · rw [card_insert_of_notMem (h.fresh k (by omega)), h.size]
  · intro i t m
    rcases mem_insert.mp m with eq|u
    · have := (ne i (by omega)).mp eq
      omega
    exact h.fresh i (by omega) u
  · intro i u
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,
      h.bits i u,mem_insert,ne i u]
    exact or_comm
  · intro i u
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,
      h.blocked i u,r.edge k lt i u,mem_insert,ne i u]
    constructor
    · rintro ((old|eq)|e)
      · rcases old with m|⟨x,m,e⟩
        · exact .inl (.inr m)
        exact .inr ⟨x,.inr m,e⟩
      · exact .inl (.inl eq)
      exact .inr ⟨f k,.inl rfl,e.symm⟩
    rintro ((eq|m)|⟨x,(rfl|m),e⟩)
    · exact .inl (.inr eq)
    · exact .inl (.inl (.inl m))
    · exact .inr e.symm
    exact .inl (.inl (.inr ⟨x,m,e⟩))

theorem walk_sound {maxOnly : Bool} (r : Layout G Q g f) (le : k ≤ g.length)
    (h : State G Q f g.length k a b s I) {z : ℕ × ℕ} (m : z ∈ walk maxOnly g k a b s) :
    ∃ T ⊆ Q, Independent G T ∧ T.card = z.2 ∧ Codes f g.length z.1 T := by
  induction k generalizing a b s I with
  | zero =>
    rw [walk] at m
    split at m
    · obtain rfl := List.mem_singleton.mp m
      exact ⟨I,h.sub,h.ind,h.size,h.bits⟩
    exact (List.not_mem_nil m).elim
  | succ k ih =>
    rw [walk,List.mem_append] at m
    rcases m with m|m
    · exact ih (by omega) h.skip m
    split at m
    next => exact (List.not_mem_nil m).elim
    next free => exact ih (by omega) (h.take r (by omega) free) m

theorem walk_complete {maxOnly : Bool} (r : Layout G Q g f)
    (row : J ⊆ Q ∧ Independent G J) (maximal : maxOnly = true → MaxRow G Q J)
    (le : k ≤ g.length)
    (h : State G Q f g.length k a b s I) (sub : I ⊆ J)
    (agree : ∀ i, k ≤ i → i < g.length → f i ∈ J → f i ∈ I) :
    ∃ z ∈ walk maxOnly g k a b s, Codes f g.length z.1 J ∧ J.card = z.2 := by
  induction k generalizing a b s I with
  | zero =>
    have eq : I = J := Subset.antisymm sub (by
      intro x m
      obtain ⟨i,t,rfl⟩ := r.onto x (row.1 m)
      exact agree i (Nat.zero_le _) t m)
    subst I
    have allBits : maxOnly = true → (List.range g.length).all b.testBit = true := by
      intro on
      apply List.all_eq_true.mpr
      intro i u
      have t := List.mem_range.mp u
      apply (h.blocked i t).mpr
      by_contra no
      have ind := h.ind.insert_of (b := f i) (fun x m e => no (.inr ⟨x,m,e⟩))
      have small : insert (f i) J ⊆ J :=
        (maximal on).2 ⟨insert_subset (r.point i t) h.sub,ind⟩ (subset_insert _ _)
      exact no (.inl (small (mem_insert_self _ _)))
    rw [walk,ite_eq_left allBits]
    exact ⟨(a,s),List.mem_singleton.mpr rfl,h.bits,h.size⟩
  | succ k ih =>
    have t : k < g.length := by omega
    by_cases m : f k ∈ J
    · have free : b.testBit k ≠ true := by
        intro e
        rcases (h.blocked k t).mp e with u|⟨x,u,d⟩
        · exact h.fresh k (by omega) u
        exact row.2 m (sub u) d
      obtain ⟨z,w,p⟩ := ih (by omega) (h.take r t free) (insert_subset m sub) (by
        intro i l u v
        by_cases eq : i = k
        · rw [eq]
          exact mem_insert_self _ _
        exact mem_insert_of_mem (agree i (by omega) u v))
      rw [walk,ite_eq_right free]
      exact ⟨z,List.mem_append.mpr (.inr w),p⟩
    obtain ⟨z,w,p⟩ := ih (by omega) h.skip sub (by
      intro i l u v
      have ne : i ≠ k := by rintro rfl; exact m v
      exact agree i (by omega) u v)
    rw [walk]
    exact ⟨z,List.mem_append.mpr (.inl w),p⟩

theorem Layout.sound (r : Layout G Q g f) {z : ℕ × ℕ} (m : z ∈ rows g) :
    ∃ T ⊆ Q, Independent G T ∧ T.card = z.2 ∧ Codes f g.length z.1 T :=
  walk_sound (maxOnly := true) r (le_refl _) (initial G Q f _) m

theorem Layout.complete (r : Layout G Q g f) (mx : MaxRow G Q J) :
    ∃ z ∈ rows g, Codes f g.length z.1 J := by
  obtain ⟨z,m,c,_⟩ := walk_complete (maxOnly := true) r mx.1 (fun _ => mx)
    (le_refl _) (initial G Q f _) (empty_subset _) (by intro i l u; omega)
  exact ⟨z,m,c⟩

theorem Layout.all_sound (r : Layout G Q g f) {z : ℕ × ℕ} (m : z ∈ allRows g) :
    ∃ T ⊆ Q, Independent G T ∧ T.card = z.2 ∧ Codes f g.length z.1 T :=
  walk_sound (maxOnly := false) r (le_refl _) (initial G Q f _) m

theorem Layout.all_complete (r : Layout G Q g f) (sub : J ⊆ Q) (ind : Independent G J) :
    ∃ z ∈ allRows g, Codes f g.length z.1 J ∧ J.card = z.2 :=
  walk_complete (maxOnly := false) r ⟨sub,ind⟩ (by simp)
    (le_refl _) (initial G Q f _) (empty_subset _) (by intro i l u; omega)

end
end Erdos151.ActiveCuts.RowMasks
