import MathProofs.HasseJump.Selection

/-! # Clique-width terms and the effect of their contexts

The same syntax describes directed and undirected terms. Edges and colours
are read on the support only. In particular a union does not import any
off-support values. At a cut we keep both outside neighbourhoods and the
binary relation of label pairs still to be joined above the cut.
-/

namespace HasseJump.Clique

inductive Term (V K : Type) where
  | empty (i : K)
  | leaf (x : V) (i : K)
  | fork (l r : Term V K)
  | paint (i j : K) (t : Term V K)
  | link (i j : K) (t : Term V K)

namespace Term

variable {V K : Type}

def nodes : Term V K → ℕ
  | .empty _ | .leaf _ _ => 1
  | .fork l r => l.nodes + r.nodes + 1
  | .paint _ _ t | .link _ _ t => t.nodes + 1

variable [DecidableEq V]

def verts : Term V K → Finset V
  | .empty _ => ∅
  | .leaf x _ => {x}
  | .fork l r => l.verts ∪ r.verts
  | .paint _ _ t | .link _ _ t => t.verts

def Valid : Term V K → Prop
  | .empty _ | .leaf _ _ => True
  | .fork l r => l.Valid ∧ r.Valid ∧ ∀ x ∈ l.verts, x ∉ r.verts
  | .paint _ _ t => t.Valid
  | .link i j t => t.Valid ∧ i ≠ j

variable [DecidableEq K]

def recode (i j a : K) := if a = i then j else a

def color : Term V K → V → K
  | .empty i, _ | .leaf _ i, _ => i
  | .fork l r, x => if x ∈ l.verts then l.color x else r.color x
  | .paint i j t, x => recode i j (t.color x)
  | .link _ _ t, x => t.color x

def rect (directed : Bool) (i j a b : K) : Prop :=
  (a = i ∧ b = j) ∨ (directed = false ∧ a = j ∧ b = i)

def edge (directed : Bool) : Term V K → V → V → Prop
  | .empty _, _, _ | .leaf _ _, _, _ => False
  | .fork l r, x, y =>
    (x ∈ l.verts ∧ y ∈ l.verts ∧ l.edge directed x y) ∨
    (x ∈ r.verts ∧ y ∈ r.verts ∧ r.edge directed x y)
  | .paint _ _ t, x, y => t.edge directed x y
  | .link i j t, x, y =>
    t.edge directed x y ∨ rect directed i j (t.color x) (t.color y)

def Presents (t : Term V K) (d : Bool) (G : V → V → Prop) : Prop :=
  t.Valid ∧ (∀ x, x ∈ t.verts) ∧ ∀ x y, t.edge d x y ↔ G x y

/-- Final contacts with vertices that have yet to enter the term. -/
def Twins (t : Term V K) (G : V → V → Prop) : Prop :=
  ∀ a ∈ t.verts, ∀ b ∈ t.verts, t.color a = t.color b →
    ∀ z ∉ t.verts, (G a z ↔ G b z) ∧ (G z a ↔ G z b)

structure Context (t : Term V K) (d : Bool) (G : V → V → Prop) : Prop where
  valid : t.Valid
  outside : t.Twins G
  inside : ∃ F : K → K → Prop, ∀ x ∈ t.verts, ∀ y ∈ t.verts,
    G x y ↔ t.edge d x y ∨ F (t.color x) (t.color y)

variable {d : Bool} {G : V → V → Prop} {t l r : Term V K} {i j : K}

theorem Presents.context (h : t.Presents d G) : t.Context d G := by
  refine ⟨h.1, ?_, ⟨fun _ _ => False, ?_⟩⟩
  · intro _ _ _ _ _ z hz
    exact (hz (h.2.1 z)).elim
  · intro x _ y _
    simp only [or_false, h.2.2]

theorem Context.paint (h : (paint i j t).Context d G) : t.Context d G := by
  obtain ⟨F,hF⟩ := h.inside
  refine ⟨h.valid, ?_, ⟨fun a b => F (recode i j a) (recode i j b), hF⟩⟩
  intro x hx y hy e
  exact h.outside x hx y hy (congrArg (recode i j) e)

theorem Context.link (h : (link i j t).Context d G) : t.Context d G := by
  obtain ⟨F,hF⟩ := h.inside
  refine ⟨h.valid.1, h.outside, ⟨fun a b => rect d i j a b ∨ F a b, ?_⟩⟩
  intro x hx y hy
  exact (hF x hx y hy).trans or_assoc

/-- Descend to either side of a disjoint union. -/
theorem Context.child {u : Term V K} (h : t.Context d G)
    (ok : u.Valid) (sub : ∀ x ∈ u.verts, x ∈ t.verts)
    (col : ∀ x ∈ u.verts, t.color x = u.color x)
    (same : ∀ x ∈ u.verts, ∀ y ∈ u.verts, t.edge d x y ↔ u.edge d x y)
    (none : ∀ x ∈ u.verts, ∀ z ∉ u.verts, ¬ t.edge d x z ∧ ¬ t.edge d z x) :
    u.Context d G := by
  obtain ⟨F,hF⟩ := h.inside
  refine ⟨ok, ?_, ⟨F,?_⟩⟩
  · intro x hx y hy e z hz
    have eq : t.color x = t.color y := (col x hx).trans (e.trans (col y hy).symm)
    by_cases ht : z ∈ t.verts
    · obtain ⟨xz,zx⟩ := none x hx z hz
      obtain ⟨yz,zy⟩ := none y hy z hz
      constructor
      · rw [hF x (sub x hx) z ht, hF y (sub y hy) z ht, eq,
          or_iff_right xz, or_iff_right yz]
      · rw [hF z ht x (sub x hx), hF z ht y (sub y hy), eq,
          or_iff_right zx, or_iff_right zy]
    · exact h.outside x (sub x hx) y (sub y hy) eq z ht
  · intro x hx y hy
    rw [hF x (sub x hx) y (sub y hy), same x hx y hy, col x hx, col y hy]

theorem Context.left (h : (fork l r).Context d G) : l.Context d G := by
  have sep := h.valid.2.2
  apply h.child (u := l) h.valid.1 (fun _ hx => Finset.mem_union_left _ hx)
  · intro x hx
    simp [color,hx]
  · intro x hx y hy
    simp [edge,hx,hy,sep x hx]
  · intro x hx z hz
    simp [edge,hz,sep x hx]

theorem Context.right (h : (fork l r).Context d G) : r.Context d G := by
  have sep : ∀ x ∈ r.verts, x ∉ l.verts := fun x hx hl => h.valid.2.2 x hl hx
  apply h.child (u := r) h.valid.2.1 (fun _ hx => Finset.mem_union_right _ hx)
  · intro x hx
    simp [color,sep x hx]
  · intro x hx y hy
    simp [edge,hx,hy,sep x hx]
  · intro x hx z hz
    simp [edge,hz,sep x hx]

end Term
end HasseJump.Clique
