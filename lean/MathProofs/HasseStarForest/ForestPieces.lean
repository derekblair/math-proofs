import MathProofs.HasseStarForest.IntervalPrimeFilter

/-! Expanded terms for a rooted forest. Endpoint indices zero and K+1
stand for constants zero and one. No terms are collected. -/
namespace HasseStarForest.ForestPieces
open IntervalPrimeFilter
variable {K : ℕ}

structure Term (K : ℕ) where
  sign : ℤ
  divisors : List ℕ
  factors : List (Fin (K+2))
  power : ℕ

def Good (n : ℕ) (t : Term K) : Prop :=
  t.factors.length + t.power ≤ n ∧ t.divisors.length ≤ n ∧
  (∀ d ∈ t.divisors, 0 < d ∧ d ≤ n) ∧ t.sign.natAbs = 1

def mul (a b : Term K) : Term K :=
  ⟨a.sign*b.sign, a.divisors ++ b.divisors, a.factors ++ b.factors, a.power+b.power⟩

/-- A signed primitive evaluated at the free position or at a fixed endpoint. -/
def primitive (neg : Bool) (x : Option (Fin (K+2))) (a : Term K) : Term K :=
  let s := if neg then -a.sign else a.sign
  let ds := (a.power+1) :: a.divisors
  match x with
  | none => ⟨s,ds,a.factors,a.power+1⟩
  | some i => ⟨s,ds,a.factors ++ List.replicate (a.power+1) i,0⟩

theorem mul_good {m n : ℕ} {a b : Term K} (ha : Good m a) (hb : Good n b) :
    Good (m+n) (mul a b) := by
  obtain ⟨ha,da,ea,sa⟩ := ha
  obtain ⟨hb,db,eb,sb⟩ := hb
  simp only [Good, mul, List.length_append, List.mem_append, Int.natAbs_mul, sa, sb]
  refine ⟨by omega, by omega, ?_, trivial⟩
  intro d h
  rcases h with h | h
  · obtain ⟨_,_⟩ := ea d h
    omega
  · obtain ⟨_,_⟩ := eb d h
    omega

theorem primitive_good {n : ℕ} {a : Term K} (ha : Good n a) (neg x) :
    Good (n+1) (primitive neg x a) := by
  obtain ⟨ha,da,ea,sa⟩ := ha
  have h : ∀ d ∈ (a.power+1)::a.divisors, 0 < d ∧ d ≤ n+1 := by
    intro d hd
    rcases List.mem_cons.mp hd with rfl | hd
    · omega
    · obtain ⟨_,_⟩ := ea d hd
      omega
  cases x <;> cases neg <;> simp only [Good, primitive, Bool.false_eq_true, ↓reduceIte, Int.natAbs_neg, sa, List.length_append, List.length_replicate, List.length_cons] <;>
    grind

inductive Expr (K : ℕ)
  | one
  | join (a b : Expr K)
  | vertex (allowed : Fin (K+1) → Bool) (below : Bool) (children : Expr K)
  | root (allowed : Fin (K+1) → Bool) (children : Expr K)

def size : Expr K → ℕ
  | .one => 0
  | .join a b => size a + size b
  | .vertex _ _ a | .root _ a => size a + 1

/-- For each source piece choose the integration limits by index alone.
The root integrates over the whole allowed window. -/
def limits (dir : Option Bool) (h i : Fin (K+1)) :
    Option (Option (Fin (K+2)) × Option (Fin (K+2))) :=
  match dir with
  | none => some (some i.castSucc, some i.succ)
  | some true => if i > h then none else some (some i.castSucc, if i = h then none else some i.succ)
  | some false => if i < h then none else some (if i = h then none else some i.castSucc, some i.succ)

def integrate (allowed : Fin (K+1) → Bool) (dir : Option Bool)
    (f : Fin (K+1) → List (Term K)) (h : Fin (K+1)) :=
  (List.finRange (K+1)).flatMap fun i =>
    if allowed i then
      match limits dir h i with
      | none => []
      | some (l,u) => (f i).map (primitive false u) ++ (f i).map (primitive true l)
    else []

def expand : Expr K → Fin (K+1) → List (Term K)
  | .one => fun _ => [⟨1,[],[],0⟩]
  | .join a b => fun h => (expand a h).flatMap fun x => (expand b h).map (mul x)
  | .vertex ok dir a => integrate ok (some dir) (expand a)
  | .root ok a => integrate ok none (expand a)

theorem integrate_good {n : ℕ} {f : Fin (K+1) → List (Term K)}
    (hf : ∀ i, ∀ t ∈ f i, Good n t) (ok dir h) :
    ∀ t ∈ integrate ok dir f h, Good (n+1) t := by
  intro t ht
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp ht
  split at hi
  · split at hi
    · contradiction
    · rcases List.mem_append.mp hi with hu | hl
      · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hu
        exact primitive_good (hf i a ha) _ _
      · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hl
        exact primitive_good (hf i a ha) _ _
  · contradiction

theorem expand_good (a : Expr K) (h) : ∀ t ∈ expand a h, Good (size a) t := by
  induction a generalizing h with
  | one => simp [expand, size, Good]
  | join a b ha hb =>
    intro t ht
    rw [expand] at ht
    obtain ⟨x,hx,hy⟩ := List.mem_flatMap.mp ht
    obtain ⟨y,hym,rfl⟩ := List.mem_map.mp hy
    exact mul_good (ha h _ hx) (hb h _ hym)
  | vertex ok dir a ih => exact integrate_good ih ok (some dir) h
  | root ok a ih => exact integrate_good ih ok none h

theorem coefficient {p : ℕ} [Fact p.Prime] (a : Expr K) (hp : size a < p)
    (h) (t : Term K) (ht : t ∈ expand a h) :
    Reduces p ((t.sign : ℚ) / t.divisors.prod) ((t.sign : ZMod p) / t.divisors.prod) := by
  have hd := (expand_good a h t ht).2.2.1
  refine ⟨t.sign, t.divisors.prod, ?_, by rw [Int.cast_natCast], by rw [Int.cast_natCast]⟩
  rw [Int.cast_natCast, Nat.cast_list_prod, ne_eq, List.prod_eq_zero_iff]
  intro hz
  obtain ⟨d,hm,he⟩ := List.mem_map.mp hz
  have u := hitUnit (hd d hm).1 ((hd d hm).2.trans_lt hp)
  rw [Int.cast_natCast] at u
  exact u he

end HasseStarForest.ForestPieces
