import URMBipartite

namespace URMPortEncoding.Monadic
open URMCliquePorts

/-- Vertex and set variables use separate de Bruijn indices. -/
inductive Formula : ℕ → ℕ → Type where
  | eq {n k} (x y : Fin n) : Formula n k
  | mate {n k} (x y : Fin n) : Formula n k
  | edge {n k} (x y : Fin n) : Formula n k
  | mem {n k} (x : Fin n) (s : Fin k) : Formula n k
  | partnerMem {n k} (x : Fin n) (s : Fin k) : Formula n k
  | neg {n k} (a : Formula n k) : Formula n k
  | conj {n k} (a b : Formula n k) : Formula n k
  | imp {n k} (a b : Formula n k) : Formula n k
  | every {n k} (a : Formula (n+1) k) : Formula n k
  | someV {n k} (a : Formula (n+1) k) : Formula n k
  | everySet {n k} (a : Formula n (k+1)) : Formula n k
  | someSet {n k} (a : Formula n (k+1)) : Formula n k

variable {V : Type*} (G : V → V → Prop) (p : V → V)

def cons {A : Type*} {n : ℕ} (a : A) (v : Fin n → A) : Fin (n+1) → A :=
  Fin.cases a v

def holds : {n k : ℕ} → Formula n k → (Fin n → V) → (Fin k → Set V) → Prop
  | _, _, .eq x y, v, _ => v x = v y
  | _, _, .mate x y, v, _ => v y = p (v x)
  | _, _, .edge x y, v, _ => G (v x) (v y)
  | _, _, .mem x s, v, w => v x ∈ w s
  | _, _, .partnerMem x s, v, w => p (v x) ∈ w s
  | _, _, .neg a, v, w => ¬ holds a v w
  | _, _, .conj a b, v, w => holds a v w ∧ holds b v w
  | _, _, .imp a b, v, w => holds a v w → holds b v w
  | _, _, .every a, v, w => ∀ x, holds a (cons x v) w
  | _, _, .someV a, v, w => ∃ x, holds a (cons x v) w
  | _, _, .everySet a, v, w => ∀ s, holds a v (cons s w)
  | _, _, .someSet a, v, w => ∃ s, holds a v (cons s w)

open Formula

/-- Sets in scope are Y, X. Under the final quantifiers the vertices are y, x, u. -/
def witness : Formula 0 2 :=
  conj (every (imp (mem 0 0) (mem 0 1)))
    (someV (conj (mem 0 0) (conj (neg (partnerMem 0 0))
      (every (imp (mem 0 0) (every (imp (neg (mem 0 0))
        (imp (mem 0 1) (imp (edge 1 0) (conj (eq 1 2) (mate 2 0)))))))))))

def sentence : Formula 0 0 :=
  everySet (imp (someV (mem 0 0))
    (imp (every (imp (mem 0 0) (partnerMem 0 0))) (someSet witness)))

theorem meaning : holds G p sentence Fin.elim0 Fin.elim0 ↔ Bridges G p := by
  rfl

theorem bipartite_iff [Fintype V] [DecidableEq V] (hp : IsMatching G p)
    (sym : ∀ ⦃x y⦄, G x y → G y x)
    (side : V → Prop) (cross : ∀ ⦃x y⦄, G x y → (side x ↔ ¬ side y)) :
    holds G p sentence Fin.elim0 Fin.elim0 ↔ UniqueMate G p :=
  (meaning G p).trans ⟨unique_of_bridges hp,fun h => bridges_of_bipartite h sym side cross⟩

end URMPortEncoding.Monadic
