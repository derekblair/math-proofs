import MathProofs.HasseJump.BagLeafComposeOutput
import MathProofs.HasseJump.BagLeafPort

/-! # Complementary realizations of the two projections

A retained position spends the incoming load on one side and the
local private size on the other. A genuine empty terminal is still
retained. Only an absent successor supplies empty padding to both.
-/

namespace HasseJump.Frontier.Detour.Leaf.Port.Interior
open Finset Discovery

variable {n k d i j : ℕ} {c : Config n} {pool : List (Cell n)}
  {v x y : Cell n} {a : Kids (Cell n)} {w : Discovery.Tree (Cell n)}
  {B C S : Area n} {p q l r h z : Slot n} {s t : Target n}

inductive Matched (k : ℕ) : Slot n → Slot n → Prop where
  | absent : Matched k none none
  | present {u v : Target n} : Mate k u v → Matched k (some u) (some v)

theorem Matched.expand (hl : Matched k l p) (hr : Matched k r q)
    (fit : C.card + i + j ≤ k+1) :
    Mate k (expandAt C i l r) (expandAt C j p q) := by
  cases hl with
  | absent =>
    cases hr with
    | absent => exact .tip fit
    | present b => exact .fork fit b (.pad k)
  | present a =>
    cases hr with
    | absent => exact .fork fit a (.pad k)
    | present b => exact .fork fit a b

structure Complement (c : Config n) (S : Area n) (k : ℕ) (x : Cell n)
    (input projection : Slot n) : Prop where
  reads : Reads input projection
  partner : ∀ u, projection = some u → ∃ t, Mate k u t ∧ Admits c S k x t

theorem Complement.route (m : Complement c S k x p l)
    (sym : ∀ u b, c.graph u b = c.graph b u) (base : Admits c c.outgoing k x x.out.target)
    (live : p.isSome = active B S x) :
    ∃ q, Matched k l q ∧ Offers c S B k x q := by
  have eq : l.isSome = active B S x := by
    have both : l.isSome = p.isSome := by cases m.reads <;> rfl
    exact both.trans live
  cases l with
  | none =>
    have off : ¬ active B S x = true := by simp [← eq]
    exact ⟨_,.absent,base.off sym off⟩
  | some u =>
    obtain ⟨_,b,f⟩ := m.partner u rfl
    exact ⟨_,.present b,f⟩

theorem consume_partner (sym : ∀ u b, c.graph u b = c.graph b u)
    (ok : graphOK c v x y) {get : Cell n → Slot n}
    (fit : v.bag.card + load (get v) ≤ k+1)
    (test : port v.bag S get v x y = true)
    (bx : Admits c c.outgoing k x x.out.target) (by' : Admits c c.outgoing k y y.out.target)
    (mx : Complement c S k x (get x) l) (my : Complement c S k y (get y) r) :
    Complement c S k v (get v) (consume (get v) l r) := by
  refine ⟨consume_spec (port_follows test) mx.reads my.reads,?_⟩
  rw [port,decide_eq_true_eq] at test
  obtain ⟨ax,ay,mask,_⟩ := test
  obtain ⟨p,lp,pa⟩ := mx.route sym bx ax
  obtain ⟨q,rq,qa⟩ := my.route sym by' ay
  intro u eq
  cases e : get v with
  | none => simp [consume,e] at eq
  | some t =>
    have face : t.mask = v.bag ∩ S := mask t (by simp [e])
    rw [consume,e,Option.map_some,face] at eq
    obtain rfl := Option.some.inj eq
    rw [e] at fit
    have sz := card_sdiff_add_card_inter v.bag S
    exact ⟨_,lp.expand (j := (v.bag \ S).card) rq (by omega),
      emit sym ok (by omega) le_rfl pa qa⟩

/-- The same cell and the same two subderivations are used for all three tests. -/
structure Projections (c : Config n) (k : ℕ) (v : Cell n) (p q : Slot n) : Prop where
  ready : Ready c.price c.cap v.out
  output : Admits c c.outgoing k v v.out.target
  first : Complement c c.first k v v.fst p
  second : Complement c c.second k v v.snd q

theorem no_projection (c : Config n) (k : ℕ) : Projections c k blank none none :=
  ⟨blank_ready c,empty_output c k,⟨.off,by simp⟩,⟨.off,by simp⟩⟩

theorem next_projections (sym : ∀ u b, c.graph u b = c.graph b u) (cap : c.cap = k+1)
    (m : a ∈ (system c pool).rules v)
    (x : Projections c k (left a) l h) (y : Projections c k (right a) r z) :
    Projections c k v (consume v.fst l r) (consume v.snd h z) := by
  obtain ⟨ok,_,fit,one,two,_⟩ := fired_test m
  exact ⟨(output_spec m x.ready y.ready).1,output_step sym cap m x.ready y.ready x.output y.output,
    consume_partner (get := Cell.fst) sym ok (by omega) one x.output y.output x.first y.first,
    consume_partner (get := Cell.snd) sym ok (by omega) two x.output y.output x.second y.second⟩

theorem projections (sym : ∀ u b, c.graph u b = c.graph b u) (cap : c.cap = k+1)
    (m : Builds (system c pool) d v w) :
    Projections c k v (project Cell.fst w) (project Cell.snd w) := by
  induction m with
  | old _ ih => exact ih
  | tip _ rule => exact next_projections sym cap rule (no_projection c k) (no_projection c k)
  | one _ rule _ ih => exact next_projections sym cap rule ih (no_projection c k)
  | two _ rule _ _ il ir => exact next_projections sym cap rule il ir

theorem projected_roots (sym : ∀ u b, c.graph u b = c.graph b u) (cap : c.cap = k+1)
    (hit : v ∈ roots c pool s t) :
    let w := (scan c pool).read v
    ∃ a b f g, project Cell.fst w = some a ∧ project Cell.snd w = some b ∧
      Expansion s a ∧ Expansion t b ∧ Mate k a f ∧ Mate k b g ∧
      v.bag ∈ Leaf.roots c.graph c.localBag c.first k f ∧
      v.bag ∈ Leaf.roots c.graph c.localBag c.second k g ∧
      v.bag ∈ Leaf.roots c.graph c.localBag c.outgoing k v.out.target := by
  obtain ⟨key,eq,_⟩ := mem_filter.mp hit
  have h : Builds (system c pool) pool.toFinset.card v ((scan c pool).read v) := read_builds key
  have m := projections sym cap h
  obtain ⟨_,a,b,pa,pb,ea,eb⟩ := replay hit
  obtain ⟨f,lf,rf⟩ := m.first.partner a pa
  obtain ⟨g,lg,rg⟩ := m.second.partner b pb
  exact ⟨a,b,f,g,pa,pb,ea,eb,lf,lg,rf.root eq,rg.root eq,m.output.root eq⟩

end HasseJump.Frontier.Detour.Leaf.Port.Interior
