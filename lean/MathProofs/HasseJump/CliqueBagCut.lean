import MathProofs.HasseJump.CliqueTerm
import MathProofs.HasseJump.CliqueBagJoin

/-! # A small interface at a cut of a clique-width expression

A colour class above the threshold can have only a small set of
outside neighbours. The graph in these tests is the final graph.
-/

namespace HasseJump.Clique.Biclique
open Finset
open scoped Classical
noncomputable section

variable {V K : Type}

/-- No disjoint complete rectangle with both sides larger than d. -/
def Thin (G : V → V → Prop) (d : ℕ) : Prop :=
  ∀ A B : Finset V, Disjoint A B → d < A.card →
    (∀ x ∈ A, ∀ y ∈ B, G x y) → B.card ≤ d

variable [DecidableEq V] [DecidableEq K] {G : V → V → Prop}
  {t u : Term V K} {d : ℕ} {x y : V}

def group (t : Term V K) (i : K) := t.verts.filter fun x => t.color x = i

def core (d : ℕ) (t : Term V K) :=
  t.verts.filter fun x => d < (group t (t.color x)).card

theorem mem_group {i : K} : x ∈ group t i ↔ x ∈ t.verts ∧ t.color x = i :=
  mem_filter

theorem mem_core : x ∈ core d t ↔ x ∈ t.verts ∧ d < (group t (t.color x)).card :=
  mem_filter

theorem grow (d : ℕ) (sub : t.verts ⊆ u.verts)
    (coarse : ∀ x ∈ t.verts, ∀ y ∈ t.verts, t.color x = t.color y → u.color x = u.color y) :
    core d t ⊆ core d u := by
  intro x hx
  obtain ⟨a,b⟩ := mem_core.mp hx
  refine mem_core.mpr ⟨sub a,b.trans_le (card_le_card ?_)⟩
  intro y hy
  obtain ⟨c,e⟩ := mem_group.mp hy
  exact mem_group.mpr ⟨sub c,coarse y c x a e⟩

theorem separate (thin : Thin G d) (l : t.Twins G) (r : u.Twins G)
    (sep : ∀ z ∈ t.verts, z ∉ u.verts) (a : x ∈ core d t) (b : y ∈ core d u) :
    ¬ G x y := by
  intro e
  obtain ⟨hx,sx⟩ := mem_core.mp a
  obtain ⟨hy,sy⟩ := mem_core.mp b
  apply sy.not_ge
  refine thin (group t (t.color x)) _ (disjoint_left.mpr ?_) sx ?_
  · exact fun _ p q => sep _ (mem_group.mp p).1 (mem_group.mp q).1
  · intro v hv w hw
    obtain ⟨p,i⟩ := mem_group.mp hv
    obtain ⟨q,j⟩ := mem_group.mp hw
    have vy := (l v p x hx i y (fun h => sep y h hy)).1.mpr e
    exact (r w q y hy j v (sep v p)).2.mpr vy

variable [Fintype V]

def exterior (G : V → V → Prop) (t : Term V K) (i : K) : Finset V :=
  univ.filter fun y => y ∉ t.verts ∧ ∃ x ∈ group t i, G x y

theorem mem_exterior {i : K} : y ∈ exterior G t i ↔
    y ∉ t.verts ∧ ∃ x ∈ group t i, G x y := by simp only [exterior,mem_filter,mem_univ,true_and]

def part (G : V → V → Prop) (d : ℕ) (t : Term V K) (i : K) :=
  if d < (group t i).card then exterior G t i else group t i

theorem part_small (thin : Thin G d) (twins : t.Twins G) (i : K) :
    (part G d t i).card ≤ d := by
  unfold part
  split
  · next big =>
    refine thin (group t i) _ (disjoint_left.mpr ?_) big ?_
    · exact fun _ a b => (mem_exterior.mp b).1 (mem_group.mp a).1
    · intro v hv w hw
      obtain ⟨outside,z,hz,e⟩ := mem_exterior.mp hw
      obtain ⟨p,a⟩ := mem_group.mp hv
      obtain ⟨q,b⟩ := mem_group.mp hz
      exact (twins v p z q (a.trans b.symm) w outside).1.mpr e
  · next small => exact le_of_not_gt small

variable [Fintype K]

def rim (G : V → V → Prop) (d : ℕ) (t : Term V K) :=
  univ.biUnion (part G d t)

theorem rim_small (thin : Thin G d) (twins : t.Twins G) :
    (rim G d t).card ≤ Fintype.card K * d := by
  calc
    _ ≤ ∑ i : K, (part G d t i).card := card_biUnion_le
    _ ≤ ∑ _i : K, d := sum_le_sum fun i _ => part_small thin twins i
    _ = _ := by simp

theorem mem_rim : y ∈ rim G d t ↔
    (y ∈ t.verts ∧ y ∉ core d t) ∨ (y ∉ t.verts ∧ ∃ x ∈ core d t, G x y) := by
  constructor
  · intro h
    obtain ⟨i,_,m⟩ := mem_biUnion.mp h
    unfold part at m
    split at m
    · next big =>
      obtain ⟨out,a,ha,e⟩ := mem_exterior.mp m
      obtain ⟨v,c⟩ := mem_group.mp ha
      exact .inr ⟨out,a,mem_core.mpr ⟨v,by rw [c]; exact big⟩,e⟩
    · next small =>
      obtain ⟨v,c⟩ := mem_group.mp m
      refine .inl ⟨v,fun hy => small ?_⟩
      rw [← c]
      exact (mem_core.mp hy).2
  · rintro (⟨v,no⟩|⟨out,a,ha,e⟩)
    · have h : ¬ d < (group t (t.color y)).card := fun b => no (mem_core.mpr ⟨v,b⟩)
      refine mem_biUnion.mpr ⟨t.color y,mem_univ _,?_⟩
      rw [part,if_neg h]
      exact mem_group.mpr ⟨v,rfl⟩
    · obtain ⟨v,b⟩ := mem_core.mp ha
      refine mem_biUnion.mpr ⟨t.color a,mem_univ _,?_⟩
      rw [part,if_pos b]
      exact mem_exterior.mpr ⟨out,a,mem_group.mpr ⟨v,rfl⟩,e⟩

end
end HasseJump.Clique.Biclique
