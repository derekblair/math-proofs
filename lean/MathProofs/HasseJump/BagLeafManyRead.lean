import MathProofs.HasseJump.BagLeafManyScan

/-! # Soundness of the first successful read at an arbitrary degree

The output covers each local edge and each edge of every input in a
single linked decomposition. For the conclusion about the whole graph
the site must separate edges, as it does for regions of a guide.
-/

namespace HasseJump.Frontier.Detour.Leaf.Port.Many
open Finset Guide Interior Interior.Weave Discovery

variable {m n d : ℕ} {c : Scan m n} {v x y : Label m n} {l r : GuideTree n}
  {s : Fin m → Target n} {g : Fin m → GuideTree n}
  {pool : List (Label m n)} {w : Discovery.Tree (Label m n)}

structure Local (c : Scan m n) (v : Label m n) (l : GuideTree n) : Prop where
  valid : Leaf.Valid c.graph c.site.area l
  root : l.bag = v.bag
  names : l.names = v.seen

theorem leaf (sub : v.bag ⊆ c.site.area) (eq : v.seen = v.bag) :
    Local c v (.tip v.bag) := by
  refine ⟨⟨sub,trivial,?_⟩,rfl,eq.symm⟩
  intro i h
  exact ((mem_sdiff.mp h).2 (mem_sdiff.mp h).1).elim

theorem node (sym : ∀ i j, c.graph i j = c.graph j i)
    (h : test c v x y = true) (a : Local c x l) (b : Local c y r) :
    Local c v (.fork v.bag l r) := by
  obtain ⟨ok,left,right⟩ := rule h
  refine ⟨(valid_fork sym).mpr ⟨ok.valid.bag.trans ok.valid.seen,
    a.valid,b.valid,?_,?_,?_⟩,rfl,?_⟩
  · rwa [row,a.root,a.names]
  · rwa [row,b.root,b.names]
  · rw [a.names,b.names]
    exact ok.meet
  rw [GuideTree.names,a.names,b.names,← ok.names]

theorem local_read (sym : ∀ i j, c.graph i j = c.graph j i)
    (b : Builds (system c pool) d v w) : Local c v (localTree w) := by
  induction b with
  | old _ ih => exact ih
  | tip _ h =>
    have a := (rule (passed h)).1
    exact leaf (a.valid.bag.trans a.valid.seen) (by simpa [left,right,blank] using a.names)
  | one _ h _ ih =>
    exact node sym (passed h) ih (leaf (v := blank) (empty_subset _) rfl)
  | two _ h _ _ il ir => exact node sym (passed h) il ir

def Separated (c : Scan m n) :=
  ∀ i ∈ c.site.total, ∀ j ∈ c.site.total, c.graph i j = true →
    (i ∈ c.site.area ∧ j ∈ c.site.area) ∨ ∃ a, i ∈ c.site.side a ∧ j ∈ c.site.side a

theorem Joint.whole {z : GuideTree n} (h : Joint c.site c.k v v.target l g z)
    (sym : ∀ i j, c.graph i j = c.graph j i) (sep : Separated c)
    (ok : Local c v l) (all : v.seen = c.site.area)
    (good : ∀ i, Whole c.graph (c.site.side i) c.k (g i)) :
    Whole c.graph c.site.total c.k z := by
  have parts : namesOf g = c.site.side := funext fun i => (good i).names
  have eq : z.names = c.site.total := by rw [h.names,Label.names,parts,all,Site.total]
  refine ⟨h.linked,eq,?_,small h.realizes⟩
  intro i a j b e
  rw [eq] at a b
  rcases sep i a j b e with ⟨p,q⟩ | ⟨u,p,q⟩
  · rw [← all,← ok.names] at p q
    obtain ⟨W,m,u,v⟩ := ok.valid.covers sym i p j q e
    obtain ⟨B,r,t⟩ := h.localKeep W m
    exact ⟨B,r,t u,t v⟩
  rw [← (good u).names] at p q
  obtain ⟨W,m,a,b⟩ := (good u).cover i p j q e
  obtain ⟨B,r,t⟩ := h.kept u W m
  exact ⟨B,r,t a,t b⟩

def together (sym : ∀ i j, c.graph i j = c.graph j i) (sep : Separated c)
    (hit : v ∈ roots c pool s) (good : ∀ i, Whole c.graph (c.site.side i) c.k (g i))
    (real : ∀ i, Realizes (c.site.side i) (c.site.adh i) c.k (s i) (g i)) :
    {z // Whole c.graph c.site.total c.k z ∧
      Joint c.site c.k v v.target (localTree ((scan c pool).read v)) g z} := by
  obtain ⟨key,all,eq⟩ := mem_filter.mp hit
  have b : Builds (system c pool) pool.toFinset.card v ((scan c pool).read v) :=
    read_builds key
  obtain ⟨z,h⟩ := (arm b).supply eq real (fun i => (good i).linked) (fun i => (good i).names.le)
  exact ⟨z,h.whole sym sep (local_read sym b) all good,h⟩

end HasseJump.Frontier.Detour.Leaf.Port.Many
