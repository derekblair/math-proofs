import MathProofs.HasseJump.BagLeafInteriorRead

/-! # A finite depth bound for the exposed output groups

Count seen boundary names and then those absent at the current bag.
Both counts decrease weakly on descent. At equality a surviving
unary successor has the same mask, so it extends the first group.
-/

namespace HasseJump.Frontier.Detour.Leaf.Port.Interior
open Finset Discovery Slack

variable {n d e : ℕ} {c : Config n} {pool : List (Cell n)}
  {S C : Area n} {v x y : Cell n} {t : Discovery.Tree (Cell n)}
  {p q : Head n} {i : ℕ}

def belowBag (S : Area n) (v : Cell n) := (v.seen ∩ S) \ v.bag

def level (S : Area n) (v : Cell n) :=
  (v.seen ∩ S).card + (belowBag S v).card

theorem level_le (S : Area n) (v : Cell n) : level S v ≤ 2*S.card := by
  have a : (v.seen ∩ S).card ≤ S.card := card_le_card inter_subset_right
  have b : (belowBag S v).card ≤ (v.seen ∩ S).card := card_le_card sdiff_subset
  unfold level
  omega

theorem drops (sub : x.seen ⊆ v.seen) (link : v.bag ∩ x.seen ⊆ x.bag)
    (bx : x.bag ⊆ x.seen) (bv : v.bag ⊆ v.seen) :
    level S x ≤ level S v ∧
    (level S x = level S v → x.bag ∩ S = v.bag ∩ S ∧ x.seen ∩ S = v.seen ∩ S) := by
  have small : x.seen ∩ S ⊆ v.seen ∩ S := inter_subset_inter_right sub
  have priv : belowBag S x ⊆ belowBag S v := by
    intro a ha
    obtain ⟨m,f⟩ := mem_sdiff.mp ha
    exact mem_sdiff.mpr ⟨small m,fun h => f (link (mem_inter.mpr ⟨h,(mem_inter.mp m).1⟩))⟩
  have a := card_le_card small
  have b := card_le_card priv
  unfold level
  refine ⟨by omega,fun eq => ?_⟩
  have whole := eq_of_subset_of_card_le small (by omega)
  have part := eq_of_subset_of_card_le priv (by omega)
  refine ⟨?_,whole⟩
  ext z
  have h := Finset.ext_iff.mp whole z
  have g := Finset.ext_iff.mp part z
  simp only [belowBag,mem_sdiff,mem_inter] at h g ⊢
  exact ⟨fun ⟨m,s⟩ => ⟨by
    by_contra no
    exact (g.mpr ⟨h.mp ⟨bx m,s⟩,no⟩).2 m,s⟩,
    fun ⟨m,s⟩ => ⟨link (mem_inter.mpr ⟨m,(h.mpr ⟨bv m,s⟩).1⟩),s⟩⟩

theorem split_drop (le : level S x ≤ level S v)
    (same : level S x = level S v → x.seen ∩ S = v.seen ∩ S)
    (sub : y.seen ⊆ v.seen) (sep : x.seen ∩ y.seen ⊆ v.bag)
    (live : active v.bag S y = true) : level S x < level S v := by
  refine lt_of_le_of_ne le fun eq => ?_
  apply of_decide_eq_true live
  intro z m
  obtain ⟨h,j⟩ := mem_inter.mp m
  have u : z ∈ v.seen ∩ S := mem_inter.mpr ⟨sub h,j⟩
  rw [← same eq] at u
  exact sep (mem_inter.mpr ⟨(mem_inter.mp u).1,h⟩)

inductive Layer (c : Config n) : ℕ → Head n → Prop where
  | tip {d : ℕ} {C : Area n} {i : ℕ} : Ready c.price c.cap (.tip C i) → Layer c d (.tip C i)
  | fork {d : ℕ} {C : Area n} {w : List ℕ} {p q : Head n} : Ready c.price c.cap (.fork C w p.target q.target) →
      Layer c d p → Layer c d q → Layer c (d+1) (.fork C w p.target q.target)

theorem Layer.mono (h : Layer c d p) (le : d ≤ e) : Layer c e p := by
  induction h generalizing e with
  | tip m => exact .tip m
  | fork m _ _ il ir =>
    cases e with
    | zero => omega
    | succ j => exact .fork m (il (by omega)) (ir (by omega))

theorem Layer.unary (h : Layer c (d+1) p) (le : d ≤ e)
    (same : d = e → mask p = C)
    (ok : Ready c.price c.cap (Head.unary (c.price C) c.cap C i p)) :
    Layer c (e+1) (Head.unary (c.price C) c.cap C i p) := by
  cases h with
  | @tip _ D j ready => exact .fork (p := .tip D j) (q := blank.out) ok (.tip ready) (.tip (blank_ready c))
  | @fork _ D w a b ready l r =>
    by_cases eq : C = D
    · subst D
      simp only [Head.unary,ite_true,Head.shorten] at ok ⊢
      exact .fork ok (l.mono le) (r.mono le)
    have strict : d+1 ≤ e := by
      have ne : d ≠ e := fun h => eq (same h).symm
      omega
    simp only [Head.unary,ite_eq_right eq] at ok ⊢
    exact .fork (p := .fork D w a.target b.target) (q := blank.out) ok
      ((Layer.fork ready l r).mono strict) (.tip (blank_ready c))

end HasseJump.Frontier.Detour.Leaf.Port.Interior
