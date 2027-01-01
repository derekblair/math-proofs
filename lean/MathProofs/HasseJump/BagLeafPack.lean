import MathProofs.HasseJump.BagLeafEdit

/-! # A quadratic script budget

One symbol creates a group, with separate opcodes for one and two
children. A unary opcode supplies padding without editing the mask
back to the empty set. Prefixing within the exposed group only
changes its word.
-/

namespace HasseJump.Frontier.Detour.Leaf.Port.Interior.Edit
open Finset Slack Discovery

variable {n d e i : ℕ} {c : Config n} {C : Area n} {p : Head n}

inductive Packed (c : Config n) : Head n → ℕ → Prop where
  | tip {C : Area n} {i d : ℕ} : C ⊆ c.outgoing → Ready c.price c.cap (.tip C i) →
      1 ≤ d → Packed c (.tip C i) d
  | one {C : Area n} {w : List ℕ} {p : Head n} {j d : ℕ} : C ⊆ c.outgoing →
      Ready c.price c.cap (.fork C w p.target (.tip ∅ 0)) →
      Packed c p j → j + gap C (mask p) + 1 ≤ d →
      Packed c (.fork C w p.target (.tip ∅ 0)) d
  | two {C : Area n} {w : List ℕ} {p q : Head n} {j k d : ℕ} : C ⊆ c.outgoing →
      Ready c.price c.cap (.fork C w p.target q.target) →
      Packed c p j → Packed c q k →
      (j + gap C (mask p)) + (k + gap C (mask q)) + 1 ≤ d →
      Packed c (.fork C w p.target q.target) d

theorem Packed.sub (h : Packed c p d) : mask p ⊆ c.outgoing := by
  cases h <;> assumption

theorem Packed.unary (h : Packed c p d) (sub : C ⊆ c.outgoing)
    (le : d ≤ e) (base : 2 ≤ e)
    (step : mask p ≠ C → d + gap C (mask p) + 1 ≤ e)
    (ok : Ready c.price c.cap (Head.unary (c.price C) c.cap C i p)) :
    Packed c (Head.unary (c.price C) c.cap C i p) e := by
  by_cases eq : mask p = C
  · subst C
    cases h with
    | tip s r =>
      exact .one (p := .tip _ _) s ok (.tip s r (le_refl 1)) (by simp [mask]; exact base)
    | one s _ l b =>
      simp only [mask,Head.unary,ite_true,Head.shorten] at ok ⊢
      exact .one s ok l (b.trans le)
    | two s _ l r b =>
      simp only [mask,Head.unary,ite_true,Head.shorten] at ok ⊢
      exact .two s ok l r (b.trans le)
  have size := step eq
  cases p with
  | tip => exact .one sub ok h size
  | fork D w l r =>
    have ne : C ≠ D := Ne.symm eq
    simp only [Head.unary,ite_eq_right ne] at ok ⊢
    exact .one sub ok h size

variable {S : Area n} {v x y : Cell n} {pool : List (Cell n)}
  {t : Discovery.Tree (Cell n)}

theorem two_le_room (S : Area n) (v : Cell n) : 2 ≤ room S v :=
  (Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_left _ (le_max_left 1 _))

/-- Pay the edit distance and a new parent on every strict drop. -/
theorem pay (cost : level S x + i ≤ level S v) (lt : level S x < level S v) :
    room S x + i + 1 ≤ width S x * (2 * level S v + 2) := by
  have pos : 1 ≤ width S x := le_max_left _ _
  unfold room
  rw [Nat.add_assoc]
  refine (Nat.add_le_add_left (Nat.le_mul_of_pos_left _ pos) _).trans ?_
  rw [← Nat.mul_add]
  exact Nat.mul_le_mul_left _ (by omega)

theorem unary (a : Bounded c x) (b : Packed c x.out (room c.outgoing x))
    (inc : x.seen ⊆ v.seen) (link : v.bag ∩ x.seen ⊆ x.bag)
    (sub : v.bag ⊆ v.seen) (le : width c.outgoing x ≤ width c.outgoing v)
    (ok : Ready c.price c.cap (Head.unary (c.price (v.bag ∩ c.outgoing)) c.cap
      (v.bag ∩ c.outgoing) i x.out)) :
    Packed c (Head.unary (c.price (v.bag ∩ c.outgoing)) c.cap
      (v.bag ∩ c.outgoing) i x.out) (room c.outgoing v) := by
  obtain ⟨weak,same⟩ := drops (S := c.outgoing) inc link a.sub sub
  refine b.unary inter_subset_right (Nat.mul_le_mul le (by omega)) (two_le_room _ _) ?_ ok
  intro ne
  have lt := lt_of_le_of_ne weak fun h => ne (a.face.trans (same h).1)
  rw [a.face]
  exact (pay (edits inc link a.sub sub) lt).trans (Nat.mul_le_mul_right _ le)

theorem combine (ok : graphOK c v x y) (eq : v.out = output c v x y)
    (ready : Ready c.price c.cap v.out)
    (a : Bounded c x) (b : Bounded c y)
    (px : Packed c x.out (room c.outgoing x)) (py : Packed c y.out (room c.outgoing y)) :
    Packed c v.out (room c.outgoing v) := by
  obtain ⟨_,seen,leftOK,rightOK,sep⟩ := ok
  have sub : v.bag ⊆ v.seen := by rw [seen]; exact subset_union_left
  have l : x.seen ⊆ v.seen := by rw [seen]; exact subset_union_left.trans subset_union_right
  have r : y.seen ⊆ v.seen := by rw [seen]; exact subset_union_right.trans subset_union_right
  have hl : v.bag ∩ x.seen ⊆ x.bag := (of_decide_eq_true leftOK).1
  have hr : v.bag ∩ y.seen ⊆ y.bag := (of_decide_eq_true rightOK).1
  have sum := fresh_sum (S := c.outgoing) l r sep
  rw [eq,output,keep,keep] at ready ⊢
  by_cases m : active v.bag c.outgoing x = true
  · by_cases f : active v.bag c.outgoing y = true
    · rw [ite_eq_left m,ite_eq_left f,send] at ready ⊢
      obtain ⟨le,h⟩ := drops (S := c.outgoing) l hl a.sub sub
      obtain ⟨re,j⟩ := drops (S := c.outgoing) r hr b.sub sub
      have dl := split_drop le (fun e => (h e).2) r sep f
      have dr := split_drop re (fun e => (j e).2) l (by rw [inter_comm]; exact sep) m
      have both := (Nat.add_le_add (width_le hl m) (width_le hr f)).trans sum
      refine .two inter_subset_right ready px py ?_
      rw [a.face,b.face]
      have paid := Nat.add_le_add (pay (edits l hl a.sub sub) dl) (pay (edits r hr b.sub sub) dr)
      rw [← Nat.add_mul] at paid
      have bill : _ ≤ room c.outgoing v := paid.trans (Nat.mul_le_mul_right _ both)
      omega
    rw [ite_eq_left m,ite_eq_right f,send] at ready ⊢
    exact unary a px l hl sub ((width_le hl m).trans ((Nat.le_add_right _ _).trans sum)) ready
  by_cases f : active v.bag c.outgoing y = true
  · rw [ite_eq_right m,ite_eq_left f,send] at ready ⊢
    exact unary b py r hr sub ((width_le hr f).trans ((Nat.le_add_left _ _).trans sum)) ready
  rw [ite_eq_right m,ite_eq_right f,send] at ready ⊢
  exact .tip inter_subset_right ready (le_trans (by decide : 1 ≤ 2) (two_le_room _ _))

theorem empty (c : Config n) : Packed c blank.out (room c.outgoing blank) :=
  .tip (empty_subset _) (blank_ready c) (le_trans (by decide : 1 ≤ 2) (two_le_room _ _))

theorem pack (h : Builds (system c pool) d v t) : Packed c v.out (room c.outgoing v) := by
  induction h with
  | old _ ih => exact ih
  | tip _ m =>
    obtain ⟨ok,_,_,_,_,eq⟩ := fired_test m
    exact combine ok eq (output_spec m (blank_ready c) (blank_ready c)).1
      (blank_bound c) (blank_bound c) (empty c) (empty c)
  | one _ m a ih =>
    obtain ⟨ok,_,_,_,_,eq⟩ := fired_test m
    exact combine ok eq (output_spec m (bounded a).ready (blank_ready c)).1
      (bounded a) (blank_bound c) ih (empty c)
  | two _ m a b il ir =>
    obtain ⟨ok,_,_,_,_,eq⟩ := fired_test m
    exact combine ok eq (output_spec m (bounded a).ready (bounded b).ready).1
      (bounded a) (bounded b) il ir

end HasseJump.Frontier.Detour.Leaf.Port.Interior.Edit
