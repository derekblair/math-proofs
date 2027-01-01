import MathProofs.HasseJump.BagLeafLayoutMinor

/-! # Finding the contracted host without building a quotient tree

An expensive edge with a piece vertex strictly below it must
carry the entire piece below it. Inductively, either all the piece
vertices seen below a node are already present in its contracted
bag, or a single contracted bag further down hosts the entire piece.
The construction also gives the address of such a bag.
-/

namespace HasseJump.Frontier.Detour.Leaf.Port.Price.Nested
open Finset Guide Select Improve

variable {n k a m : ℕ} {G H : Fin n → Fin n → Bool} {B U : Area n}
  {g : GuideTree n} {f : Fin n → Fin n}

/-- If the price exceeds the threshold, the two open sides cannot
both contain piece vertices. The names here are images under the
contraction of the graph, before any guide edges are contracted. -/
def Unsplit (G : Fin n → Fin n → Bool) (a : ℕ) (f : Fin n → Fin n)
    (U B : Area n) (g : GuideTree n) : Prop :=
  a < toll G B g → U ∩ g.names.image f ⊆ B.image f ∨ U ⊆ g.names.image f

def Undivided (G : Fin n → Fin n → Bool) (a : ℕ) (f : Fin n → Fin n)
    (U : Area n) : GuideTree n → Prop
  | .tip _ => True
  | .fork B l r => Unsplit G a f U B l ∧ Unsplit G a f U B r ∧
      Undivided G a f U l ∧ Undivided G a f U r

def HostsHere (G : Fin n → Fin n → Bool) (a : ℕ) (f : Fin n → Fin n)
    (U : Area n) (g : GuideTree n) : Prop :=
  U ∩ g.names.image f ⊆ (localNames G a g).image f

def HostBelow (G : Fin n → Fin n → Bool) (a : ℕ) (f : Fin n → Fin n)
    (U : Area n) (g : GuideTree n) : Prop :=
  ∃ p t, g.at p = some t ∧ t.Linked ∧ U ⊆ (localNames G a t).image f

theorem Unsplit.resolve (h : Unsplit G a f U B g) (link : g.Linked)
    (child : HostsHere G a f U g ∨ HostBelow G a f U g) :
    U ∩ g.names.image f ⊆ B.image f ∪ (attached G a B g).image f ∨
      HostBelow G a f U g := by
  rcases child with here | found
  · by_cases cheap : toll G B g ≤ a
    · left
      rw [attached,ite_eq_left cheap]
      exact here.trans subset_union_right
    rcases h (lt_of_not_ge cheap) with top | all
    · exact .inl (top.trans subset_union_left)
    exact .inr ⟨[],g,GuideTree.at_nil _,link,(subset_inter subset_rfl all).trans here⟩
  exact .inr found

theorem Undivided.descend (h : Undivided G a f U g) (link : g.Linked) :
    HostsHere G a f U g ∨ HostBelow G a f U g := by
  induction g with
  | tip => exact .inl inter_subset_right
  | fork B l r il ir =>
    obtain ⟨ul,ur,hl,hr⟩ := h
    rcases ul.resolve link.1 (il hl link.1) with left | ⟨p,t,atp,lt,s⟩
    · rcases ur.resolve link.2.1 (ir hr link.2.1) with right | ⟨p,t,atp,lt,s⟩
      · left
        unfold HostsHere
        simp only [GuideTree.names,local_fork,image_union]
        intro x hx
        obtain ⟨u,m⟩ := mem_inter.mp hx
        rcases mem_union.mp m with b | m
        · exact mem_union_left _ b
        rcases mem_union.mp m with i | j
        · exact (mem_union.mp (left (mem_inter.mpr ⟨u,i⟩))).elim
            (mem_union_left _) (fun y => mem_union_right _ (mem_union_left _ y))
        exact (mem_union.mp (right (mem_inter.mpr ⟨u,j⟩))).elim
          (mem_union_left _) (fun y => mem_union_right _ (mem_union_right _ y))
      exact .inr ⟨true :: p,t,by rw [GuideTree.at_right]; exact atp,lt,s⟩
    exact .inr ⟨false :: p,t,by rw [GuideTree.at_left]; exact atp,lt,s⟩

theorem Undivided.host (h : Undivided G a f U g) (link : g.Linked)
    (seen : U ⊆ g.names.image f) : HostBelow G a f U g := by
  rcases h.descend link with here | below
  · exact ⟨[],g,GuideTree.at_nil _,link,(subset_inter subset_rfl seen).trans here⟩
  exact below

theorem Undivided.layout (h : Undivided G a f U g) (link : g.Linked)
    (seen : U ⊆ g.names.image f) (sizes : ∀ B ∈ g.bags, B.card ≤ m)
    (sym : ∀ i j, G i j = G j i) (symH : ∀ i j, H i j = H j i)
    (low : a ≤ k) (model : MinorMap (improve G k) H U f) :
    ∃ L, Layout (induced H U) (3*a) L U ∧ ∀ C ∈ L, C.card ≤ m := by
  obtain ⟨p,t,atp,lt,support⟩ := h.host link seen
  exact minor_layout sym symH low model lt
    (fun B i => sizes B (GuideTree.at_bags g p t atp i)) support

end HasseJump.Frontier.Detour.Leaf.Port.Price.Nested
