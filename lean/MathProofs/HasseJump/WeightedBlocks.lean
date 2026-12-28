import MathProofs.HasseJump.WeightedTable

/-! # Independent choices of both port names in each colour

Build a linear expression without any links. A vertex is a colour and
an index within that colour. A register may name one such index or be
vacant. These are intermediate rows, before the root acceptance test.
-/

namespace HasseJump.Clique.Verifier.Weighted.Blocks
open Term Finset

variable {K A : Type}

def line (i : K) : List (K × A) → Term (K × A) K
  | [] => .empty i
  | x :: xs => .fork (.leaf x x.1) (line i xs)

variable [DecidableEq K] [DecidableEq A]

theorem support (i : K) (xs : List (K × A)) : (line i xs).verts = xs.toFinset := by
  induction xs with
  | nil => simp [line,verts]
  | cons x xs ih => simp [line,verts,ih]

theorem colour (i : K) (xs : List (K × A)) (x : K × A) (hx : x ∈ (line i xs).verts) :
    (line i xs).color x = x.1 := by
  induction xs with
  | nil => simp [line,verts] at hx
  | cons y ys ih =>
    rw [line,verts,mem_union] at hx
    rw [line,color]
    split
    · rename_i h
      have eq : x = y := mem_singleton.mp h
      rw [eq,color]
    · rename_i h
      exact ih (hx.resolve_left h)

theorem valid (i : K) {xs : List (K × A)} (nd : xs.Nodup) : (line i xs).Valid := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨no,rest⟩ := List.nodup_cons.mp nd
    refine ⟨trivial,ih rest,?_⟩
    intro y hy
    have eq : y = x := mem_singleton.mp hy
    rw [eq,support,List.mem_toFinset]
    exact no

theorem no_edges (i : K) (xs : List (K × A)) (x y : K × A) :
    ¬ (line i xs).edge true x y := by
  induction xs with
  | nil => simp [line,edge]
  | cons z zs ih => simp [line,edge,ih]

theorem presents (i : K) {xs : List (K × A)} (nd : xs.Nodup) (all : ∀ x, x ∈ xs) :
    (line i xs).Presents true (fun _ _ => False) := by
  refine ⟨valid i nd,?_,fun x y => iff_of_false (no_edges i xs x y) id⟩
  intro x
  rw [support,List.mem_toFinset]
  exact all x

def marks (t : Term (K × A) K) (u : Bank A K) (d : Bool) : Finset (K × A) :=
  t.verts.filter fun x => u d x.1 = some x.2

variable {xs : List (K × A)} {t : Term (K × A) K}

theorem read_marks (all : ∀ x, x ∈ xs) (labels : ∀ x ∈ t.verts, t.color x = x.1)
    (u : Bank A K) : load t (save xs t (marks t u)) = marks t u := by
  funext d
  ext x
  rw [load,mem_filter,save]
  constructor
  · exact fun h => (of_decide_eq_true (List.find?_some h.2)).1
  · intro hx
    obtain ⟨mx,ex⟩ := mem_filter.mp hx
    refine ⟨mx,?_⟩
    cases e : xs.find? (fun y => decide (y ∈ marks t u d ∧ t.color y = t.color x)) with
    | none => exact (List.find?_eq_none.mp e x (all x) (decide_eq_true ⟨hx,rfl⟩)).elim
    | some y =>
      have hy : y ∈ marks t u d ∧ t.color y = t.color x :=
        of_decide_eq_true (List.find?_some e)
      obtain ⟨my,ey⟩ := mem_filter.mp hy.1
      have first := (labels y my).symm.trans (hy.2.trans (labels x mx))
      rw [first] at ey
      exact congrArg some (Prod.ext first (Option.some.inj (ey.symm.trans ex)))

theorem distinct (i : K) (all : ∀ x, x ∈ xs) :
    Function.Injective (marks (line i xs)) := by
  intro u v eq
  have agree (d : Bool) (j : K) (a : A) : u d j = some a ↔ v d j = some a := by
    have mem : (j,a) ∈ (line i xs).verts := by rw [support,List.mem_toFinset]; exact all _
    have e : (j,a) ∈ marks (line i xs) u d ↔ (j,a) ∈ marks (line i xs) v d := by rw [eq]
    simpa only [marks,mem_filter,mem,true_and] using e
  funext d j
  cases e : u d j with
  | some a => exact ((agree d j a).mp e).symm
  | none =>
    cases f : v d j with
    | none => rfl
    | some a => exact (Option.noConfusion (e.symm.trans ((agree d j a).mpr f)))

end HasseJump.Clique.Verifier.Weighted.Blocks
