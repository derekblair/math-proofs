import MathProofs.HasseJump.BagLeafManyCompare
import MathProofs.HasseJump.BagLeafManyRule

/-! # Scanning a finite directory at an arbitrary degree

For every candidate try zero, one and two successors in that order.
Check the interfaces independently, using a single pair of successors
for all of them. The outgoing comparison uses the rounded load at the
actual mask.
-/

namespace HasseJump.Frontier.Detour.Leaf.Port.Many
open Finset Guide Interior Interior.Weave Discovery

deriving instance DecidableEq for Label

structure Scan (m n : ℕ) where
  site : Site m n
  graph : Fin n → Fin n → Bool
  k : ℕ
  price : Area n → ℕ

variable {m n d : ℕ} {c : Scan m n} {v x y : Label m n}
  {s : Fin m → Target n} {a : Kids (Label m n)}
  {pool : List (Label m n)} {w : Discovery.Tree (Label m n)}

def left : Kids (Label m n) → Label m n
  | .stop => blank
  | .one x | .two x _ => x

def right : Kids (Label m n) → Label m n
  | .stop | .one _ => blank
  | .two _ y => y

def charge (c : Scan m n) (v : Label m n) :=
  Slack.roundUp (c.price (v.bag ∩ c.site.out)) (c.k+1 - (v.bag ∩ c.site.out).card)
    (v.debt c.site.out)

def test (c : Scan m n) (v x y : Label m n) :=
  decide (v.bag ⊆ v.seen ∧ v.seen ⊆ c.site.area ∧
    (∀ i, (body (v.slot i)).mask ⊆ v.bag ∧ (body (v.slot i)).boundary ⊆ v.seen ∧
      follows (v.slot i) (x.slot i) (y.slot i) = true) ∧
    v.bag.card + ∑ i, load (v.slot i) ≤ c.k+1 ∧
    v.seen = v.bag ∪ (x.seen ∪ y.seen) ∧
    allows c.graph c.site.area v.bag (x.bag,x.seen) = true ∧
    allows c.graph c.site.area v.bag (y.bag,y.seen) = true ∧
    x.seen ∩ y.seen ⊆ v.bag ∧
    compareOut (raw c.site v x y (charge c v)) v.target = true)

def options (pool : List (Label m n)) : List (Kids (Label m n)) :=
  .stop :: (pool.map Kids.one ++ pool.flatMap fun x => pool.map (Kids.two x))

def system (c : Scan m n) (pool : List (Label m n)) : System (Label m n) :=
  ⟨pool.toFinset,fun v => (options pool).filter fun a => test c v (left a) (right a)⟩

def scan (c : Scan m n) (pool : List (Label m n)) :=
  Discovery.run (system c pool) pool.toFinset.card

def roots (c : Scan m n) (pool : List (Label m n)) (s : Fin m → Target n) :=
  (scan c pool).keys.filter fun v => v.seen = c.site.area ∧ ∀ i, v.slot i = some (s i)

theorem mem_roots : v ∈ roots c pool s ↔
    (∃ j t, Builds (system c pool) j v t) ∧ v.seen = c.site.area ∧ ∀ i, v.slot i = some (s i) := by
  rw [roots,mem_filter,scan]
  exact and_congr mem_run Iff.rfl

theorem rule (hit : test c v x y = true) :
    Rule c.site c.k v x y (charge c v) ∧
      allows c.graph c.site.area v.bag (x.bag,x.seen) = true ∧
      allows c.graph c.site.area v.bag (y.bag,y.seen) = true := by
  unfold test at hit
  obtain ⟨sub,seen,p,fit,names,l,r,meet,e⟩ := of_decide_eq_true hit
  exact ⟨⟨⟨sub,seen,fun i => (p i).1,fun i => (p i).2.1,fit⟩,names,
    (of_decide_eq_true l).1,(of_decide_eq_true r).1,meet,fun i => (p i).2.2,
    Slack.le_roundUp _ _ _,compareOut_iff.mp e⟩,l,r⟩

theorem passed (hit : a ∈ (system c pool).rules v) : test c v (left a) (right a) = true :=
  (List.mem_filter.mp hit).2

def label : Discovery.Tree (Label m n) → Label m n
  | .tip v | .one v _ | .two v _ _ => v

def localTree : Discovery.Tree (Label m n) → GuideTree n
  | .tip v => .tip v.bag
  | .one v l => .fork v.bag (localTree l) (.tip ∅)
  | .two v l r => .fork v.bag (localTree l) (localTree r)

theorem label_eq (h : Builds (system c pool) d v w) : label w = v := by
  induction h with
  | old _ ih => exact ih
  | tip | one | two => rfl

def Accepted (c : Scan m n) : Discovery.Tree (Label m n) → Prop
  | .tip v => test c v blank blank = true
  | .one v l => test c v (label l) blank = true ∧ Accepted c l
  | .two v l r => test c v (label l) (label r) = true ∧ Accepted c l ∧ Accepted c r

theorem accepted (h : Builds (system c pool) d v w) : Accepted c w := by
  induction h with
  | old _ ih => exact ih
  | tip _ a => rw [Accepted]; simpa only [left,right] using passed a
  | one _ a l ih => rw [Accepted,label_eq l]; exact ⟨by simpa only [left,right] using passed a,ih⟩
  | two _ a l r il ir => rw [Accepted,label_eq l,label_eq r]; exact ⟨by simpa only [left,right] using passed a,il,ir⟩

def runTree (c : Scan m n) :
    (w : Discovery.Tree (Label m n)) → Accepted c w → Armed c.site c.k (label w) (localTree w)
  | .tip _, h => fire (rule h).1
      (fun W b => ⟨W,mem_insert.mpr (.inl (mem_singleton.mp b)),subset_rfl⟩)
      (padding _ _) (padding _ _)
  | .one _ l, h => fire (rule h.1).1 (.refl _) (runTree c l h.2) (padding _ _)
  | .two _ l r, h => fire (rule h.1).1 (.refl _) (runTree c l h.2.1) (runTree c r h.2.2)

def arm (h : Builds (system c pool) d v w) : Armed c.site c.k v (localTree w) :=
  (label_eq h) ▸ runTree c w (accepted h)

end HasseJump.Frontier.Detour.Leaf.Port.Many
