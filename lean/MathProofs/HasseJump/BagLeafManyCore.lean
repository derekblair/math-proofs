import MathProofs.HasseJump.BagLeafManyAttach

/-! # A common fork with any finite number of incoming records -/

namespace HasseJump.Frontier.Detour.Leaf.Port.Many
open Finset Guide Interior Interior.Weave

variable {m n k : ℕ} {c : Site m n} {v x y : Label m n} {a b : Fin m → Slot n}
  {g l r : Fin m → GuideTree n} {t u w z j : GuideTree n} {d : ℕ}

def send (c : Site m n) (v x : Label m n) : Slot n :=
  if x.seen ∩ c.out ⊆ v.bag then none else some x.target

def raw (c : Site m n) (v x y : Label m n) (d : ℕ) :=
  expandAt (v.bag ∩ c.out) d (send c v x) (send c v y)

structure Rule (c : Site m n) (k : ℕ) (v x y : Label m n) (d : ℕ) : Prop where
  valid : Valid c k v
  names : v.seen = v.bag ∪ (x.seen ∪ y.seen)
  left : v.bag ∩ x.seen ⊆ x.bag
  right : v.bag ∩ y.seen ⊆ y.bag
  meet : x.seen ∩ y.seen ⊆ v.bag
  read : ∀ i, follows (v.slot i) (x.slot i) (y.slot i) = true
  cost : v.debt c.out ≤ d
  raise : Raises (raw c v x y d) v.target

theorem Joint.output (h : Joint c k x x.target u l j) (f : Frame c k x l)
    (v : Label m n) (g : Fin m → GuideTree n) :
    Output c.total c.out (v.root g) k j (send c v x) := by
  unfold send
  split
  · rename_i sub
    refine ⟨small h.realizes,?_⟩
    rw [h.names,Label.names,f.names.restrict c.sub]
    exact sub.trans (local_le _ _)
  exact h.realizes

theorem Rule.choice (h : Rule c k v x y d) (f : Frame c k v g) :
    v.root g ∈ Leaf.choices c.total c.out k (raw c v x y d).mask
      (load (some (raw c v x y d))) := by
  unfold raw
  cases send c v x <;> cases send c v y <;> exact f.choice h.cost

theorem Rule.gate (h : Rule c k v x y d) (f : Frame c k v g)
    (fl : Frame c k x l) (fr : Frame c k y r)
    (s : ∀ i, Divide (c.side i) (c.adh i) k (a i) (b i) (g i) (l i) (r i))
    (hl : Joint c k x x.target u l j) (hr : Joint c k y y.target w r z) :
    Gate (v.root g) j z := by
  rw [Gate,hl.names,hl.root,hr.names,hr.root]
  exact ⟨f.root.cross fl.names (h.left.trans (local_le _ _))
      (fun i => (s i).gate.1.trans (side_le _ (rootsOf l) i)),
    f.root.cross fr.names (h.right.trans (local_le _ _))
      (fun i => (s i).gate.2.1.trans (side_le _ (rootsOf r) i)),
    fl.names.cross fr.names (h.meet.trans (local_le _ _))
      (fun i => (s i).gate.2.2.trans (side_le _ (rootsOf g) i))⟩

theorem Rule.combine (h : Rule c k v x y d)
    (s : ∀ i, Divide (c.side i) (c.adh i) k (a i) (b i) (g i) (l i) (r i)) :
    v.root g ∪ (x.names l ∪ y.names r) = v.names g := by
  ext p
  simp only [Label.root,Label.names,mem_union,mem_region,h.names,rootsOf,namesOf]
  constructor
  · rintro ((e|⟨i,e⟩)|((e|⟨i,e⟩)|(e|⟨i,e⟩)))
    · exact .inl (.inl e)
    · exact .inr ⟨i,(g i).bag_subset_names e⟩
    · exact .inl (.inr (.inl e))
    · exact .inr ⟨i,by rw [(s i).names]; exact mem_union_right _ (mem_union_left _ e)⟩
    · exact .inl (.inr (.inr e))
    exact .inr ⟨i,by rw [(s i).names]; exact mem_union_right _ (mem_union_right _ e)⟩
  rintro ((e|(e|e))|⟨i,e⟩)
  · exact .inl (.inl e)
  · exact .inr (.inl (.inl e))
  · exact .inr (.inr (.inl e))
  rw [(s i).names] at e
  rcases mem_union.mp e with p | p
  · exact .inl (.inr ⟨i,p⟩)
  rcases mem_union.mp p with q | q
  · exact .inr (.inl (.inr ⟨i,q⟩))
  exact .inr (.inr (.inr ⟨i,q⟩))

def joinCore (h : Rule c k v x y d) (f : Frame c k v g)
    (fl : Frame c k x l) (fr : Frame c k y r) (base : Keeps t (.fork v.bag u w))
    (s : ∀ i, Divide (c.side i) (c.adh i) k (a i) (b i) (g i) (l i) (r i))
    (hl : Joint c k x x.target u l j) (hr : Joint c k y y.target w r z) :
    Merged c k v (raw c v x y d) t g := by
  obtain ⟨_,o,real⟩ := mount_slots (f.choice h.cost) (hl.output fl v g)
    (hr.output fr v g) hl.linked hr.linked (h.gate f fl fr s hl hr)
  refine ⟨_,o.bag,?_,o.linked,real,base.trans (o.covers (local_le _ _)
    hl.localKeep hr.localKeep),fun i => (s i).cover.trans
      (o.covers (side_le _ (rootsOf g) i) (hl.kept i) (hr.kept i))⟩
  rw [o.names,hl.names,hr.names]
  exact h.combine s

end HasseJump.Frontier.Detour.Leaf.Port.Many
