import MathProofs.C10StrongClique.Ports.Paths

namespace C10Profile.Ports
open Finset SimpleGraph
open C8Skeleton (Graph)

structure Data (n : ℕ) where
  upper : Graph
  active : ℕ
  missing : List ℕ
  reject : List (Fin (n+5) × ℕ × ℕ)

variable {n d : ℕ}

def active (s : Data n) (x : P n) : Bool := s.active.testBit x.val
def w (s : Data n) (x y : P n) := s.missing[(2*(n+5))*x.val+y.val]!

def Enough (d : ℕ) (l u : Rel n) (s : Data n) :=
  ∀ x y, x ≠ y → u x y = true → graph s.upper x y = false →
    l x y = false ∧ l y x = false ∧
      (d ≤ (row l x).card ∨ d ≤ (row l y).card ∨ Path l (w s x y) 9 x y)

instance (l u : Rel n) (s) : Decidable (Enough d l u s) := by unfold Enough; infer_instance

def Denied (d : ℕ) (l : Rel n) (s : Data n) (x y : P n) (a : ℕ) :=
  graph s.upper x y = false ∧ (d ≤ (row l y).card ∨ Path l a 8 x y)

instance (l : Rel n) (s x y a) : Decidable (Denied d l s x y a) := by unfold Denied; infer_instance

def Inactive (d : ℕ) (l : Rel n) (s : Data n) :=
  ∀ x, active s x = false → (row l x).card < d →
    let r := s.reject[x.val]!
    Denied d l s x (side r.1 false) r.2.1 ∧ Denied d l s x (side r.1 true) r.2.2

instance (l : Rel n) (s) : Decidable (Inactive d l s) := by unfold Inactive; infer_instance

def possible (s : Data n) (x y : P n) :=
  ∀ i : Fin (n+5),
    graph s.upper x (side i false) = true ∨ graph s.upper x (side i true) = true ∨
    graph s.upper y (side i false) = true ∨ graph s.upper y (side i true) = true

instance (s : Data n) (x y) : Decidable (possible s x y) := by unfold possible; infer_instance

def internal (l : Rel n) (s : Data n) := (univ : Finset (P n × P n)).filter fun p =>
  p.1 < p.2 ∧ possible s p.1 p.2 ∧ (l p.1 p.2 = true ∨
    (active s p.1 = false ∧ active s p.2 = false ∧ graph s.upper p.1 p.2 = true))

def roots (s : Data n) := univ.filter fun x => active s x = true

def cost (d : ℕ) (l : Rel n) (s : Data n) :=
  (internal l s).card + ∑ x ∈ roots s, (d - (row l x).card)

def Valid (d : ℕ) (l u : Rel n) (s : Data n) :=
  Enough d l u s ∧ Inactive d l s ∧ (∀ x y, l x y = l y x) ∧ cost d l s ≤ target d

instance (l u : Rel n) (s) : Decidable (Valid d l u s) := by unfold Valid; infer_instance

variable {V : Type} [Fintype V] {G H : SimpleGraph V} [DecidableRel G.Adj]
    {c : P n ↪ V} {l u : Rel n} {s : Data n}

def Off (c : P n ↪ V) (v : V) := ∀ i, v ≠ c i

open scoped Classical in
noncomputable def ext (H : SimpleGraph V) [DecidableRel H.Adj] (c : P n ↪ V) (x : P n) :=
  (H.neighborFinset (c x)).filter (Off c)

omit [Fintype V] in
theorem gap (c : P n ↪ V) {l : Rel n} (x y) (no : l x y = false) : c y ∉ (row l x).map c := by
  intro h
  obtain ⟨z,hz,e⟩ := mem_map.mp h
  have := c.injective e
  subst z
  exact Bool.false_ne_true (no.symm.trans (mem_filter.mp hz).2)

theorem enclose (m : Model G H c l u) (free : Free G) (cap : ∀ x, G.degree x ≤ d)
    (up : Enough d l u s) : Model G H c l (graph s.upper) := by
  refine ⟨m.low,?_,m.pair,m.cover⟩
  intro x y e
  by_contra! no
  obtain ⟨a,b,r⟩ := up x y (fun t => e.ne (congrArg c t)) (m.high x y e) (Bool.eq_false_iff.mpr no)
  exact path9 m free ((r.resolve_left (slack m cap e (gap c x y a)).not_ge).resolve_left
    (slack m cap e.symm (gap c y x b)).not_ge) e

omit [Fintype V] in
theorem outside {c : P n ↪ V} (l : Rel n) (x) {z : V} (oz : Off c z) : z ∉ (row l x).map c := by
  intro h
  obtain ⟨i,_,e⟩ := mem_map.mp h
  exact oz i e.symm

/-- Count edges in three groups. The last group consists of exterior
edges at vertices that have no degree slots charged in the second group. -/
theorem tally [DecidableRel H.Adj] (m : Model G H c l (graph s.upper))
    (sub : H ≤ G) (strong : StrongEdges G H) (cap : ∀ x, G.degree x ≤ d)
    (sym : ∀ x y, l x y = l y x) :
    H.edgeFinset.card ≤ cost d l s + ∑ x : P n, if active s x then 0 else (ext H c x).card := by
  classical
  have allowed := m.high
  let N (x) := G.neighborFinset (c x) \ (row l x).map c
  let A := (internal l s).image fun p => s(c p.1,c p.2)
  let B := ((roots s).sigma N).image fun t => s(c t.1,t.2)
  have pay (x z) (e : H.Adj (c x) z) (p : active s x = true) (q : z ∉ (row l x).map c) :
      s(c x,z) ∈ B := mem_image.mpr ⟨⟨x,z⟩,mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_univ _,p⟩,
        mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr (sub e),q⟩⟩,rfl⟩
  have inner (x y) (lt : x < y) (e : H.Adj (c x) (c y)) : s(c x,c y) ∈ A ∪ B := by
    have allow : possible s x y := by
      intro i
      have h := sub (m.pair i)
      rcases strong e (m.pair i) with b|b|b|b|b|b|b|b
      · exact .inr (.inl (allowed x _ (b.symm ▸ h)))
      · exact .inl (allowed x _ (b.symm ▸ h.symm))
      · exact .inr (.inr (.inr (allowed y _ (b.symm ▸ h))))
      · exact .inr (.inr (.inl (allowed y _ (b.symm ▸ h.symm))))
      · exact .inl (allowed _ _ b)
      · exact .inr (.inl (allowed _ _ b))
      · exact .inr (.inr (.inl (allowed _ _ b)))
      · exact .inr (.inr (.inr (allowed _ _ b)))
    by_cases a : l x y = true
    · exact mem_union_left _ (mem_image.mpr ⟨(x,y),mem_filter.mpr ⟨mem_univ _,lt,allow,.inl a⟩,rfl⟩)
    by_cases b : active s x = true
    · exact mem_union_right _ (pay x _ e b (gap c x y (Bool.eq_false_iff.mpr a)))
    by_cases d : active s y = true
    · rw [Sym2.eq_swap]
      exact mem_union_right _ (pay y _ e.symm d (gap c y x (by rw [sym]; exact Bool.eq_false_iff.mpr a)))
    exact mem_union_left _ (mem_image.mpr ⟨(x,y),mem_filter.mpr ⟨mem_univ _,lt,allow,
      .inr ⟨Bool.eq_false_iff.mpr b,Bool.eq_false_iff.mpr d,allowed x y (sub e)⟩⟩,rfl⟩)
  let R (x : P n) : Finset V := if active s x then ∅ else ext H c x
  let C := (univ.sigma R).image fun t => s(c t.1,t.2)
  have hit (x z) (e : H.Adj (c x) z) : s(c x,z) ∈ A ∪ B ∪ C := by
    by_cases h : ∃ y, z = c y
    · apply mem_union_left
      obtain ⟨y,rfl⟩ := h
      rcases lt_or_gt_of_ne (show x ≠ y from fun t => e.ne (congrArg c t)) with lt|lt
      · exact inner _ _ lt e
      · rw [Sym2.eq_swap]; exact inner _ _ lt e.symm
    push Not at h
    by_cases act : active s x = true
    · exact mem_union_left _ (mem_union_right _ (pay _ _ e act (outside l x h)))
    apply mem_union_right
    refine mem_image.mpr ⟨⟨x,z⟩,mem_sigma.mpr ⟨mem_univ _,?_⟩,rfl⟩
    simpa [R,act,ext] using (show H.Adj (c x) z ∧ Off c z from ⟨e,h⟩)
  have inc : H.edgeFinset ⊆ A ∪ B ∪ C := by
    intro e
    induction e using Sym2.inductionOn with
    | _ x y =>
      intro he
      have a := H.mem_edgeSet.mp (mem_edgeFinset.mp he)
      rcases m.cover a with ⟨i,rfl⟩|⟨i,rfl⟩
      · exact hit i y a
      · rw [Sym2.eq_swap]; exact hit i x a.symm
  have bc : B.card ≤ ∑ x ∈ roots s, (d - (row l x).card) := by
    apply card_image_le.trans
    rw [card_sigma]
    apply sum_le_sum
    intro x _
    dsimp only [N]
    rw [card_sdiff_of_subset (fits m x),card_map,card_neighborFinset_eq_degree]
    exact Nat.sub_le_sub_right (cap _) _
  have cc : C.card ≤ ∑ x : P n, if active s x then 0 else (ext H c x).card := by
    apply card_image_le.trans
    rw [card_sigma]
    apply sum_le_sum
    intro x _
    cases h : active s x <;> simp [R,h]
  exact (card_le_card inc).trans ((card_union_le _ _).trans
    (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add card_image_le bc)) cc))

theorem bound [DecidableRel H.Adj] (m : Model G H c l u)
    (sub : H ≤ G) (strong : StrongEdges G H) (free : Free G) (cap : ∀ x, G.degree x ≤ d)
    (ok : Valid d l u s) : H.edgeFinset.card ≤ target d := by
  classical
  obtain ⟨up,off,sym,le⟩ := ok
  have model := enclose m free cap up
  have allowed := model.high
  have uses (x) (z : V) (oz : ∀ i, z ≠ c i) (e : H.Adj (c x) z) : active s x = true := by
    by_contra! no
    let r := s.reject[x.val]!
    obtain ⟨a,b⟩ := off x (Bool.eq_false_iff.mpr no) (slack m cap (sub e) (outside l _ oz))
    have ban {y t} (j : Denied d l s x y t) : c x ≠ c y ∧ ¬ G.Adj (c x) (c y) ∧ ¬ G.Adj z (c y) := by
      have p : ¬ G.Adj z (c y) := fun h => path8 m free (j.2.resolve_left
        (slack m cap h.symm (outside l _ oz)).not_ge) oz (sub e).symm h
      exact ⟨fun h => p (h ▸ (sub e).symm),
        fun h => Bool.false_ne_true (j.1.symm.trans (allowed x y h)),p⟩
    have f := ban a
    have g := ban b
    rcases strong e (m.pair r.1) with t|t|t|t|t|t|t|t
    · exact f.1 t
    · exact g.1 t
    · exact oz _ t
    · exact oz _ t
    · exact f.2.1 t
    · exact g.2.1 t
    · exact f.2.2 t
    · exact g.2.2 t
  have t := tally (s := s) model sub strong cap sym
  have z : (∑ x : P n, if active s x then 0 else (ext H c x).card) = 0 := by
    apply sum_eq_zero
    intro x _
    split
    · rfl
    rename_i h
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro v hv
    obtain ⟨a,b⟩ := mem_filter.mp hv
    exact h (uses _ _ b ((H.mem_neighborFinset _ _).mp a))
  rw [z, Nat.add_zero] at t
  exact t.trans le

end C10Profile.Ports
