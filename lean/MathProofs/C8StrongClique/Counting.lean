import MathProofs.C8StrongClique.Profile
import MathProofs.C8StrongClique.C8GraphPairedStocks
import MathProofs.C8StrongClique.C8PointwiseChartBounds

/-! The same paired count works for three, four and five matched edges.
All numerical checks below concern embeddings of *induced* support graphs. -/
namespace C8Profile
open C8Skeleton C8Skeleton.Ports C8Skeleton.ContactMask C8ActualIncidence Finset
open C8MaxMatching

variable {k : ℕ} {V : Type} [Fintype V]
  {G H : SimpleGraph V} [DecidableRel G.Adj]
  {c : Fin (2*k) ↪ V} {g : Graph} {d : ℕ}

structure Setting (G H : SimpleGraph V) [DecidableRel G.Adj] (c : Fin (2*k) ↪ V)
    (g : Graph) (d : ℕ) : Prop where
  amb : ∀ i j : Fin (2*k), adj g i.val j.val = true ↔ G.Adj (c i) (c j)
  pair : ∀ q : Fin k, H.Adj (c (pairEnd q false)) (c (pairEnd q true))
  sub : H ≤ G
  strong : StrongEdges G H
  free : Free G
  cap : ∀ v, G.degree v ≤ d
  maximum : ∀ N : Finset (V × V), IsMatching H.Adj N → N.card ≤ k

theorem Setting.row (S : Setting G H c g d) (i : Fin (2*k)) : rowCount g i ≤ d :=
  (Pointwise.rowCount_le_degree G c S.amb i).trans (S.cap _)

theorem Setting.basic (S : Setting G H c g d) :
    (∀ ⦃x y⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c) ∧
    (∀ (q : Fin k) (x y : Exterior c), H.Adj (c (pairEnd q false)) x.val →
      H.Adj (c (pairEnd q true)) y.val → x = y) := by
  classical
  let e (q : Fin k) (b : Bool) := c (pairEnd q b)
  have inj : Function.Injective (fun p : Fin k × Bool => e p.1 p.2) :=
    c.injective.comp (pairIndexEquiv k).injective
  have hm := reps_matching inj S.pair
  have hm' : ∀ N, IsMatching H.Adj N → N.card ≤ (reps e).card :=
    fun N h => by rw [reps_card inj]; exact S.maximum N h
  have off (x : V) (hx : x ∉ Set.range c) : Unmatched (reps e) x :=
    (reps_unmatched_iff e x).mpr (fun ⟨i,b,h⟩ => hx ⟨pairEnd i b,h.symm⟩)
  constructor
  · intro x y hxy
    by_contra! h
    exact unmatched_independent hm hm' (off x h.1) (off y h.2) hxy.ne hxy
  · intro q x y hx hy
    have hit : (e q false,e q true) ∈ reps e := mem_image.mpr ⟨q,mem_univ _,rfl⟩
    exact Subtype.ext (unmatched_neighbors_eq hm hm' hit (off _ x.property) (off _ y.property) hx hy)

def paired (g : Graph) (r : Fin (2*k) → ℕ) (b : Fin k → ℕ) : ℕ :=
  (insideCand (k := k) g).card +
    ∑ q : Fin k, max (r (pairEnd q false)) (max (r (pairEnd q true)) (b q))

variable [DecidableRel H.Adj]

theorem Setting.count [Fintype (Exterior c)] (S : Setting G H c g d)
    (r : Fin (2*k) → ℕ) (b : Fin k → ℕ)
    (room : ∀ i, spokeCount H c i ≤ r i)
    (both : ∀ q (x : Exterior c), H.Adj (c (pairEnd q false)) x.val →
      H.Adj (c (pairEnd q true)) x.val → 2 ≤ b q) :
    H.edgeFinset.card ≤ paired g r b := by
  let T (p : Fin k × Bool) (u : Exterior c) := H.Adj (c (pairEnd p.1 p.2)) u.val
  let : DecidableRel T := fun p u => inferInstanceAs (Decidable (H.Adj (c (pairEnd p.1 p.2)) u.val))
  have total := C8OppositePairStocks.pair_total T (fun p => r (pairEnd p.1 p.2)) b
    both (fun p => room _) S.basic.2
  have eq : (∑ p : Fin k × Bool, (univ.filter (T p)).card) =
      ∑ i : Fin (2*k), spokeCount H c i :=
    Equiv.sum_comp (pairIndexEquiv k) (fun i => spokeCount H c i)
  rw [eq] at total
  exact (total_le H c S.basic.1).trans
    (Nat.add_le_add (interior_le_insideCand c S.amb S.pair S.strong S.sub) total)

def roomAt (g : Graph) (d w : ℕ) (i : Fin (2*k)) : ℕ :=
  if w.testBit i.val then d - rowCount g i else 0

def doubleAt (r : Fin (2*k) → ℕ) (q : Fin k) : ℕ :=
  if 0 < r (pairEnd q false) ∧ 0 < r (pairEnd q true) then 2 else 0

theorem Setting.count' [Fintype (Exterior c)] (S : Setting G H c g d)
    (r : Fin (2*k) → ℕ) (room : ∀ i, spokeCount H c i ≤ r i) :
    H.edgeFinset.card ≤ paired g r (doubleAt r) := by
  have pos (i) (x : Exterior c) (h : H.Adj (c i) x.val) : 0 < r i :=
    lt_of_lt_of_le (Finset.card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,h⟩⟩) (room i)
  apply S.count r _ room
  intro q x a b
  rw [doubleAt, ite_eq_left ⟨pos _ x a,pos _ x b⟩]

structure Row (k : ℕ) where
  g : Graph
  w : ℕ
  paths : List (ContactPath k)

/-- A row rules out every overrun, or names the precise chart and cap
requiring a separate proof. -/
def Ordinary (r : Row k) (hi : ℕ) (exceptions : List (Graph × ℕ)) : Prop :=
  r.g.length = 2*k ∧ OutsideZero (k := k) r.g ∧ PortHull r.g r.w r.paths ∧
    ∀ d : Fin (hi+1), 3 ≤ d.val → (∀ i : Fin (2*k), rowCount r.g i ≤ d.val) →
      paired (k := k) r.g (roomAt r.g d.val r.w) (doubleAt (roomAt r.g d.val r.w)) ≤ target d.val ∨
      (r.g,d.val) ∈ exceptions

instance (r : Row k) (hi : ℕ) (xs : List (Graph × ℕ)) : Decidable (Ordinary r hi xs) := by
  unfold Ordinary
  infer_instance

def Closed (k : ℕ) (g : Graph) (d : ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G H : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (c : Fin (2*k) ↪ V),
    Setting G H c g d → H.edgeFinset.card ≤ target d

theorem ordinary_sound {r : Row k} {hi : ℕ} {xs : List (Graph × ℕ)}
    (h : Ordinary r hi xs) (low : 3 ≤ d) (high : d ≤ hi)
    (special : ∀ p ∈ xs, Closed k p.1 p.2) : Closed k r.g d := by
  intro V _ _ G H _ _ c S
  classical
  let : Fintype (Exterior c) := Fintype.ofFinite _
  obtain ⟨len,zero,hull,arith⟩ := h
  rcases arith ⟨d,by omega⟩ low S.row with good | bad
  · refine (S.count' (roomAt r.g d r.w) ?_).trans good
    intro i
    unfold roomAt
    split
    · exact spokeCount_le_budget r.g c S.amb S.sub d S.cap i
    · rename_i no
      apply Nat.le_of_eq
      apply spokeCount_empty c i
      intro x off e
      exact no (port_must_be_weighted r.w r.paths hull zero len c x off S.amb S.pair
        S.sub S.strong S.free i e)
  · exact special (r.g,d) bad G H c S

end C8Profile

namespace C8Profile
open C8Skeleton

/-- Relate the compact row checks to the original atlas without trusting
the output order of a certificate producer. -/
def CheckedRange (k hi : ℕ) (xs : List (Graph × ℕ))
    (get : ℕ → Option Graph) (lo stop : ℕ) : Prop :=
  ∀ i, lo ≤ i → i < stop → ∃ r : Row k, get i = some r.g ∧ Ordinary r hi xs

theorem checkedJoin {k hi xs get lo mid stop}
    (l : CheckedRange k hi xs get lo mid) (r : CheckedRange k hi xs get mid stop) :
    CheckedRange k hi xs get lo stop := by
  intro i a b
  by_cases h : i < mid
  · exact l i a h
  · exact r i (Nat.le_of_not_gt h) b

def rowChecks (k hi : ℕ) (xs : List (Graph × ℕ))
    (get : ℕ → Option Graph) : ℕ → List (Row k) → Bool
  | _, [] => true
  | i, r :: t => decide (get i = some r.g) && decide (Ordinary r hi xs) &&
      rowChecks k hi xs get (i+1) t

theorem checkedRows {k hi xs get lo stop} (rs : List (Row k))
    (len : stop = lo + rs.length)
    (ok : rowChecks k hi xs get lo rs = true) : CheckedRange k hi xs get lo stop := by
  induction rs generalizing lo with
  | nil => intro i a b; simp only [List.length_nil] at len; omega
  | cons r rs ih =>
    simp only [rowChecks, Bool.and_eq_true, decide_eq_true_eq] at ok
    intro i a b
    rcases a.eq_or_lt with eq | lt
    · subst i; exact ⟨r,ok.1⟩
    · simp only [List.length_cons] at len
      exact ih (lo := lo+1) (by omega) ok.2 i lt b

theorem checkedApply {k hi xs get stop} (all : CheckedRange k hi xs get 0 stop)
    (special : ∀ p ∈ xs, Closed k p.1 p.2) {d : ℕ} (low : 3 ≤ d) (high : d ≤ hi)
    {charts : List Graph} (same : ∀ i, get i = charts[i]?) (len : charts.length = stop)
    (j : ℕ) (hj : j < charts.length) : Closed k charts[j]! d := by
  obtain ⟨r,h,ok⟩ := all j (Nat.zero_le _) (hj.trans_eq len)
  rw [same] at h
  rw [List.getElem!_eq_getElem?_getD,h,Option.getD_some]
  exact ordinary_sound ok low high special

end C8Profile
