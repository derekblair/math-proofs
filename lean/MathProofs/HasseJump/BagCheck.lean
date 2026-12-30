import MathProofs.HasseJump.BagDecode

/-! # Finite checks for the bags at the actual tree positions

For each vertex, search the tree for a highest occurrence. For each
other occurrence check all prefixes on the path down to it. Bag values
can coincide, so every quantifier over nodes uses positions.
-/

namespace HasseJump.Frontier.BagTree
open Finset

variable {V : Type} (T : BagTree V)

theorem look_off {p : Path} (hp : p ∉ T.paths) : T.look p = [] := by
  cases h : T.look p with
  | nil => rfl
  | cons x b =>
    have hx : x ∈ T.look p := by rw [h]; exact List.mem_cons_self
    exact (hp (path_of_mem hx)).elim

variable [DecidableEq V]

def homeBit (x : V) (p : Path) : Bool :=
  decide (x ∈ T.look p ∧ ∀ q ∈ T.paths, x ∈ T.look q →
    p.isPrefixOf q = true ∧ (List.range (q.length+1)).all (fun i =>
      decide (p.isPrefixOf (q.take i) = true → x ∈ T.look (q.take i))) = true)

theorem homeBit_iff (x : V) (p : Path) : homeBit T x p = true ↔ Home T x p := by
  simp only [homeBit,decide_eq_true_eq,List.all_eq_true,List.isPrefixOf_iff_prefix]
  constructor
  · rintro ⟨here,all⟩
    refine ⟨here,fun q hq => (all q (path_of_mem hq) hq).1,?_⟩
    intro q hq r pr rq
    have idx : r.length ∈ List.range (q.length+1) :=
      List.mem_range.mpr (Nat.lt_succ_of_le rq.length_le)
    have eq : r = q.take r.length := List.prefix_iff_eq_take.mp rq
    have pi : p <+: q.take r.length := by rw [← eq]; exact pr
    have mem := (all q (path_of_mem hq) hq).2 r.length idx pi
    rwa [← eq] at mem
  · intro h
    refine ⟨h.here,fun q _ hq => ⟨h.above q hq,?_⟩⟩
    exact fun i _ pi => h.between q hq (q.take i) pi ⟨q.drop i,List.take_append_drop i q⟩

def rowsBit (k : ℕ) : Bool :=
  decide (∀ p ∈ T.paths, (T.look p).Nodup ∧ (T.look p).length ≤ k+1)

theorem rowsBit_iff (k : ℕ) :
    rowsBit T k = true ↔ ∀ p, (T.look p).Nodup ∧ (T.look p).length ≤ k+1 := by
  rw [rowsBit,decide_eq_true_eq]
  refine ⟨?_,fun h p _ => h p⟩
  intro h p
  by_cases hp : p ∈ T.paths
  · exact h p hp
  · rw [look_off T hp]
    exact ⟨List.nodup_nil,Nat.zero_le _⟩

variable [Fintype V] (G : V → V → Prop) [DecidableRel G]

def validBit (k : ℕ) : Bool :=
  (rowsBit T k &&
    decide (∀ x, ∃ p ∈ T.paths, homeBit T x p = true)) &&
    decide (∀ x y, G x y → ∃ p ∈ T.paths, x ∈ T.look p ∧ y ∈ T.look p)

theorem validBit_iff (k : ℕ) : validBit T G k = true ↔ Valid G T k := by
  simp only [validBit,Bool.and_eq_true,rowsBit_iff,decide_eq_true_eq,homeBit_iff]
  constructor
  · rintro ⟨⟨rows,homes⟩,edges⟩
    refine ⟨⟨fun p => (rows p).1,fun x _ _ => mem_univ x,?_,?_⟩,fun p => (rows p).2⟩
    · intro x _
      obtain ⟨p,_,h⟩ := homes x
      exact ⟨p,h⟩
    · intro x _ y _ e
      obtain ⟨p,_,h⟩ := edges x y e
      exact ⟨p,h⟩
  · intro h
    refine ⟨⟨fun p => ⟨h.full.distinct p,h.small p⟩,?_⟩,?_⟩
    · intro x
      obtain ⟨p,hp⟩ := h.full.home x (mem_univ x)
      exact ⟨p,path_of_mem hp.here,hp⟩
    · intro x y e
      obtain ⟨p,hx,hy⟩ := h.full.edge x (mem_univ x) y (mem_univ y) e
      exact ⟨p,path_of_mem hx,hx,hy⟩

end HasseJump.Frontier.BagTree
