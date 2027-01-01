import MathProofs.HasseJump.BagLeafComposeJoin

/-! # Capacity of the actual combined root

Read both supplied root bags from the original records. Even before
moving any attached branches, their union with the local root fits,
and its private count fits the rounded outgoing charge.
-/

namespace HasseJump.Frontier.Detour.Leaf.Port.Interior
open Finset Guide Slack Discovery

variable {n k d : ℕ} {c : Config n} {pool : List (Cell n)} {v : Cell n}
  {a : Kids (Cell n)} {w : Discovery.Tree (Cell n)} {s t : Target n}
  {A L R : Area n} {g h : GuideTree n}

structure Charges (c : Config n) (v : Cell n) : Prop where
  fit : v.bag.card + load v.fst + load v.snd ≤ c.cap
  first : ∀ z ∈ v.fst.toList, z.mask = v.bag ∩ c.first
  second : ∀ z ∈ v.snd.toList, z.mask = v.bag ∩ c.second
  terminal : c.outgoing ⊆ v.bag →
    v.out.target = .tip (v.bag ∩ c.outgoing) (amountOut c v)

theorem rule_charges (m : a ∈ (system c pool).rules v) : Charges c v := by
  obtain ⟨_,_,fit,p,q,out⟩ := fired_test m
  rw [port,decide_eq_true_eq] at p q
  refine ⟨fit,p.2.2.1,q.2.2.1,?_⟩
  intro all
  have off (x : Cell n) : keep v.bag c.outgoing x = none := by
    have h : x.seen ∩ c.outgoing ⊆ v.bag := inter_subset_right.trans all
    simp [keep,active,h]
  rw [out,output,off,off]
  rfl

theorem build_charges (m : Builds (system c pool) d v w) : Charges c v := by
  induction m with
  | old _ ih => exact ih
  | tip _ rule => exact rule_charges rule
  | one _ rule _ _ => exact rule_charges rule
  | two _ rule _ _ _ _ => exact rule_charges rule

theorem supplied_choice (p : Realizes L A k s g) :
    g.bag ∈ choices L A k s.mask (load (some s)) := by
  obtain ⟨_,e,f⟩ := p
  cases e <;> exact f.root

def combined (v : Cell n) (g h : GuideTree n) := (g.bag ∪ v.bag) ∪ h.bag

theorem combined_cost (hit : v ∈ roots c pool s t)
    (p : Realizes L c.first k s g) (q : Realizes R c.second k t h) (S : Area n) :
    (combined v g h \ S).card ≤ raw v.bag S v.fst v.snd := by
  obtain ⟨⟨_,_,b⟩,_,l,r⟩ := mem_roots.mp hit
  have m := build_charges b
  obtain ⟨_,fg,cg,_⟩ := mem_filter.mp (supplied_choice p)
  obtain ⟨_,fh,ch,_⟩ := mem_filter.mp (supplied_choice q)
  rw [m.first s (by simp [l])] at fg
  rw [m.second t (by simp [r])] at fh
  have sub : combined v g h \ S ⊆
      ((v.bag \ S) ∪ (g.bag \ c.first)) ∪ (h.bag \ c.second) := by
    intro x hx
    obtain ⟨i,o⟩ := mem_sdiff.mp hx
    by_cases root : x ∈ v.bag
    · exact mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨root,o⟩))
    rcases mem_union.mp i with y | y
    · have z := (mem_union.mp y).resolve_right root
      refine mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨z,?_⟩))
      intro e
      have u : x ∈ g.bag ∩ c.first := mem_inter.mpr ⟨z,e⟩
      rw [fg] at u
      exact root (mem_inter.mp u).1
    refine mem_union_right _ (mem_sdiff.mpr ⟨y,?_⟩)
    intro e
    have u : x ∈ h.bag ∩ c.second := mem_inter.mpr ⟨y,e⟩
    rw [fh] at u
    exact root (mem_inter.mp u).1
  rw [raw,l,r]
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add le_rfl cg)) ch))

theorem combined_fit (hit : v ∈ roots c pool s t)
    (p : Realizes L c.first k s g) (q : Realizes R c.second k t h) :
    (combined v g h).card ≤ c.cap ∧ (combined v g h \ c.outgoing).card ≤ amountOut c v := by
  obtain ⟨⟨_,_,b⟩,_⟩ := mem_roots.mp hit
  have fit := (build_charges b).fit
  refine ⟨?_,(combined_cost hit p q c.outgoing).trans (le_roundUp _ _ _)⟩
  simpa only [raw,sdiff_empty] using
    (combined_cost hit p q ∅).trans (by simpa only [raw,sdiff_empty] using fit :
      raw v.bag ∅ v.fst v.snd ≤ c.cap)

end HasseJump.Frontier.Detour.Leaf.Port.Interior
