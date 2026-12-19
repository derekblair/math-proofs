import Mathlib

namespace TreedepthCompressionForest

/-- A finite rooted forest can be represented by its strict ancestor order:
the strict ancestors of each label are totally ordered. -/
structure ForestOrder (A : Type*) where
  anc : A → A → Prop
  irrefl : ∀ a, ¬ anc a a
  trans : ∀ {a b c}, anc a b → anc b c → anc a c
  chain : ∀ {a b c}, anc a c → anc b c → a = b ∨ anc a b ∨ anc b a

def ForestOrder.Weak {A : Type*} (F : ForestOrder A) (a b : A) : Prop :=
  a = b ∨ F.anc a b

def ForestOrder.Comp {A : Type*} (F : ForestOrder A) (a b : A) : Prop :=
  F.Weak a b ∨ F.anc b a

theorem weakChain {A : Type*} (F : ForestOrder A) {a b c}
    (ha : F.Weak a c) (hb : F.Weak b c) : F.Comp a b := by
  rcases ha with rfl | ha
  · rcases hb with rfl | hb
    · exact Or.inl (Or.inl rfl)
    · exact Or.inr hb
  · rcases hb with rfl | hb
    · exact Or.inl (Or.inr ha)
    · exact (or_assoc.mpr (F.chain ha hb))

def attachedAnc {A L : Type*} (F : ForestOrder A) (tip : L → A) :
    A ⊕ L → A ⊕ L → Prop
  | Sum.inl a, Sum.inl b => F.anc a b
  | Sum.inl a, Sum.inr j => F.Weak a (tip j)
  | Sum.inr _, _ => False

/-- Add separate pendant children to arbitrary vertices of a forest. -/
def attach {A L : Type*} (F : ForestOrder A) (tip : L → A) : ForestOrder (A ⊕ L) where
  anc := attachedAnc F tip
  irrefl a := by cases a with | inl a => exact F.irrefl a | inr _ => simp [attachedAnc]
  trans := by
    intro a b c h₁ h₂
    cases a with
    | inr => exact False.elim h₁
    | inl a =>
      cases b with
      | inr => exact False.elim h₂
      | inl b =>
        cases c with
        | inl c => exact F.trans h₁ h₂
        | inr c =>
          rcases h₂ with rfl | h₂
          · exact Or.inr h₁
          · exact Or.inr (F.trans h₁ h₂)
  chain := by
    intro a b c h₁ h₂
    cases a with
    | inr => exact False.elim h₁
    | inl a =>
      cases b with
      | inr => exact False.elim h₂
      | inl b =>
        have h : a = b ∨ F.anc a b ∨ F.anc b a := by
          cases c with
          | inl c => exact F.chain h₁ h₂
          | inr c => exact or_assoc.mp (weakChain F h₁ h₂)
        rcases h with rfl | h | h
        · exact Or.inl rfl
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)

def rootedAnc {A : Type*} (F : ForestOrder A) : Unit ⊕ A → Unit ⊕ A → Prop
  | Sum.inl _, Sum.inr _ => True
  | Sum.inr a, Sum.inr b => F.anc a b
  | _, Sum.inl _ => False

/-- Add a common root above all vertices. -/
def root {A : Type*} (F : ForestOrder A) : ForestOrder (Unit ⊕ A) where
  anc := rootedAnc F
  irrefl := by intro a h; cases a with | inl => exact h | inr a => exact F.irrefl a h
  trans := by
    intro a b c h₁ h₂
    cases a <;> cases b <;> cases c <;> simp_all [rootedAnc]
    exact F.trans h₁ h₂
  chain := by
    intro a b c h₁ h₂
    cases a <;> cases b <;> cases c <;> simp_all [rootedAnc]
    exact F.chain h₁ h₂

abbrev BlockVertex {A : Type*} (width : A → ℕ) := Σ a, Fin (width a)

def blockAnc {A : Type*} (F : ForestOrder A) (width : A → ℕ)
    (x y : BlockVertex width) : Prop :=
  F.anc x.1 y.1 ∨ (x.1 = y.1 ∧ x.2.val < y.2.val)

theorem block_eq {A : Type*} {w : A → ℕ} {x y : BlockVertex w}
    (h : x.1 = y.1) (hv : x.2.val = y.2.val) : x = y := by
  cases x with | mk a i =>
  cases y with | mk b j =>
  change a = b at h
  subst b
  have he : i = j := Fin.ext hv
  subst j
  rfl

/-- Replace each forest vertex by a linearly ordered chain of descendants. -/
def blocks {A : Type*} (F : ForestOrder A) (width : A → ℕ) :
    ForestOrder (BlockVertex width) where
  anc := blockAnc F width
  irrefl := by intro a h; rcases h with h | h; exact F.irrefl _ h; omega
  trans := by
    intro a b c h₁ h₂
    rcases h₁ with h₁ | ⟨he₁,hl₁⟩ <;> rcases h₂ with h₂ | ⟨he₂,hl₂⟩
    · exact Or.inl (F.trans h₁ h₂)
    · exact Or.inl (he₂ ▸ h₁)
    · exact Or.inl (he₁.symm ▸ h₂)
    · exact Or.inr ⟨he₁.trans he₂, lt_trans hl₁ hl₂⟩
  chain := by
    intro a b c h₁ h₂
    have h : a.1 = b.1 ∨ F.anc a.1 b.1 ∨ F.anc b.1 a.1 := by
      exact or_assoc.mp (weakChain F
        (h₁.elim (fun h => Or.inr h) (fun h => Or.inl h.1))
        (h₂.elim (fun h => Or.inr h) (fun h => Or.inl h.1)))
    rcases h with h | h | h
    · rcases lt_trichotomy a.2.val b.2.val with hh | hh | hh
      · exact Or.inr (Or.inl (Or.inr ⟨h,hh⟩))
      · exact Or.inl (block_eq h hh)
      · exact Or.inr (Or.inr (Or.inr ⟨h.symm,hh⟩))
    · exact Or.inr (Or.inl (Or.inl h))
    · exact Or.inr (Or.inr (Or.inl h))

/-- Tree-depth certificate in the ancestor-order presentation. -/
structure Certificate {V : Type*} (edge : V → V → Prop) (H : ℕ) where
  forest : ForestOrder V
  depth : V → ℕ
  positive : ∀ v, 0 < depth v
  bounded : ∀ v, depth v ≤ H
  increasing : ∀ {a b}, forest.anc a b → depth a < depth b
  covers : ∀ {a b}, edge a b → forest.Comp a b

def blockCertificate {A : Type*} (F : ForestOrder A) (w o : A → ℕ) (H : ℕ)
    (separation : ∀ {a b}, F.anc a b → o a + w a ≤ o b)
    (bound : ∀ a, o a + w a ≤ H)
    (G : BlockVertex w → BlockVertex w → Prop)
    (compatible : ∀ {u v}, G u v → F.Comp u.1 v.1) :
    Certificate G H where
  forest := blocks F w
  depth u := o u.1 + u.2.val + 1
  positive _ := by omega
  bounded u := by
    have hu := u.2.isLt
    have hb := bound u.1
    omega
  increasing := by
    intro a b h
    rcases h with h | ⟨he,hl⟩
    · have hh := separation h
      have ha := a.2.isLt
      omega
    · have heo := congrArg o he
      omega
  covers := by
    intro a b hg
    rcases compatible hg with (h|h) | h
    · rcases lt_trichotomy a.2.val b.2.val with hh | hh | hh
      · exact Or.inl (Or.inr (Or.inr ⟨h,hh⟩))
      · exact Or.inl (Or.inl (block_eq h hh))
      · exact Or.inr (Or.inr ⟨h.symm,hh⟩)
    · exact Or.inl (Or.inr (Or.inl h))
    · exact Or.inr (Or.inl h)

def coverGenerated {V : Type*} (r : V → V → Prop) (a b : V) : Prop :=
  Relation.TransGen r a b ∧ ¬ ∃ c, Relation.TransGen r a c ∧ Relation.TransGen r c b

/-- Every Hasse edge of the generated strict order is an explicit generator. -/
theorem hasseSubsetGenerators {V : Type*} (r : V → V → Prop) {a b}
    (h : coverGenerated r a b) : r a b := by
  rcases h with ⟨path, no⟩
  cases path with
  | single h => exact h
  | tail hp hf => exact False.elim (no ⟨_, hp, Relation.TransGen.single hf⟩)

abbrev CoreAnchor (V E : Type*) := Unit ⊕ (V ⊕ E)

/-- One global root, a source forest of vertex anchors, and edge anchors
attached to the deeper of their endpoints. -/
def coreForest {V E : Type*} (F : ForestOrder V) (tip : E → V) :
    ForestOrder (CoreAnchor V E) :=
  root (attach F tip)

def coreWidth {V E : Type*} (q b c : ℕ) : CoreAnchor V E → ℕ
  | Sum.inl _ => q
  | Sum.inr (Sum.inl _) => b
  | Sum.inr (Sum.inr _) => c

def coreOffset {V E : Type*} (q b : ℕ) (h : V → ℕ) (tip : E → V) :
    CoreAnchor V E → ℕ
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl v) => q+b*(h v-1)
  | Sum.inr (Sum.inr e) => q+b*h (tip e)

theorem coreSeparation {V E : Type*} (F : ForestOrder V) (tip : E → V)
    (q b c : ℕ) (h : V → ℕ) (pos : ∀ v, 0 < h v)
    (inc : ∀ {u v}, F.anc u v → h u < h v) :
    ∀ {a d}, (coreForest F tip).anc a d →
      coreOffset q b h tip a + coreWidth q b c a ≤ coreOffset q b h tip d := by
  have endv (v : V) : q+b*(h v-1)+b = q+b*h v := by
    have he : h v-1+1=h v := by have := pos v; omega
    have hh := congrArg (fun n => b*n) he
    simp only [Nat.mul_add, Nat.mul_one] at hh
    omega
  intro a d hd
  cases a with
  | inl z =>
    cases d with
    | inl z' => exact False.elim hd
    | inr d =>
      cases d <;> simp [coreOffset, coreWidth]
  | inr a =>
    cases d with
    | inl z => exact False.elim hd
    | inr d =>
      cases a with
      | inr e => exact False.elim hd
      | inl v =>
        cases d with
        | inl w =>
          change q+b*(h v-1)+b ≤ q+b*(h w-1)
          rw [endv]
          have hi : h v < h w := inc hd
          exact Nat.add_le_add_left (Nat.mul_le_mul_left b (by omega)) _
        | inr e =>
          change q+b*(h v-1)+b ≤ q+b*h (tip e)
          rw [endv]
          have hi : h v ≤ h (tip e) := by
            rcases hd with he | he
            · rw [he]
            · exact (inc he).le
          exact Nat.add_le_add_left (Nat.mul_le_mul_left b hi) _

theorem coreBound {V E : Type*} (tip : E → V) (q b c d : ℕ)
    (h : V → ℕ) (pos : ∀ v, 0 < h v) (bh : ∀ v, h v ≤ d) :
    ∀ a, coreOffset q b h tip a + coreWidth q b c a ≤ q+b*d+c := by
  intro a
  cases a with
  | inl z => simp [coreOffset, coreWidth]; omega
  | inr a =>
    cases a with
    | inl v =>
      change q+b*(h v-1)+b ≤ q+b*d+c
      have he : h v-1+1=h v := by have := pos v; omega
      have he' : b*(h v-1)+b = b*h v := by
        have hh := congrArg (fun n => b*n) he
        simpa [Nat.mul_add] using hh
      rw [Nat.add_assoc, he']
      have hh := Nat.mul_le_mul_left b (bh v)
      omega
    | inr e =>
      have hh := Nat.mul_le_mul_left b (bh (tip e))
      change q+b*h (tip e)+c ≤ q+b*d+c
      omega

def pendantWidth {A L : Type*} (w : A → ℕ) : A ⊕ L → ℕ
  | Sum.inl a => w a
  | Sum.inr _ => 1

def pendantOffset {A L : Type*} (w o : A → ℕ) (atip : L → A) : A ⊕ L → ℕ
  | Sum.inl a => o a
  | Sum.inr k => o (atip k)+w (atip k)

/-- The graph used by the gadget proof can attach leaves below any
anchor block, including stalks under the global root block. -/
def compressedCertificate {V E L : Type*} (F : ForestOrder V)
    (tip : E → V) (leafTip : L → CoreAnchor V E)
    (q b c d : ℕ) (h : V → ℕ) (pos : ∀ v, 0 < h v) (bh : ∀ v, h v ≤ d)
    (inc : ∀ {u v}, F.anc u v → h u < h v)
    (G : BlockVertex (pendantWidth (coreWidth q b c : CoreAnchor V E → ℕ)) →
         BlockVertex (pendantWidth (coreWidth q b c : CoreAnchor V E → ℕ)) → Prop)
    (compat : ∀ {u v}, G u v → (attach (coreForest F tip) leafTip).Comp u.1 v.1) :
    Certificate G (q+b*d+c+1) := by
  refine blockCertificate (attach (coreForest F tip) leafTip)
    (pendantWidth (coreWidth q b c)) (pendantOffset (coreWidth q b c) (coreOffset q b h tip) leafTip)
    _ ?_ ?_ G compat
  · intro a z ha
    cases a with
    | inr l => exact False.elim ha
    | inl a =>
      cases z with
      | inl z => exact coreSeparation F tip q b c h pos inc ha
      | inr l =>
        change coreOffset q b h tip a + coreWidth q b c a ≤
          coreOffset q b h tip (leafTip l) + coreWidth q b c (leafTip l)
        rcases ha with he | he
        · rw [he]
        · have ht := coreSeparation F tip q b c h pos inc he
          omega
  · intro a
    cases a with
    | inl a =>
      exact (coreBound tip q b c d h pos bh a).trans (Nat.le_succ _)
    | inr l =>
      exact Nat.add_le_add_right (coreBound tip q b c d h pos bh (leafTip l)) 1

/-- The exact ancestor placement for an edge gadget and either endpoint:
it suffices that the chosen tip is the deeper endpoint in the source. -/
theorem vertexEdgeAncestor {V E : Type*} (F : ForestOrder V) (tip : E → V)
    (v : V) (e : E) (h : F.Weak v (tip e)) :
    (coreForest F tip).anc (Sum.inr (Sum.inl v)) (Sum.inr (Sum.inr e)) := h

theorem pendantAncestor {A L : Type*} (F : ForestOrder A) (tip : L → A) (e : L) :
    (attach F tip).anc (Sum.inl (tip e)) (Sum.inr e) := Or.inl rfl

/-- The same exact height bound for the Hasse graph, needing only generator
projection compatibility rather than any equality between generators and
Hasse edges. -/
def compressedHasseCertificate {V E L : Type*} (F : ForestOrder V)
    (tip : E → V) (leafTip : L → CoreAnchor V E)
    (q b c d : ℕ) (h : V → ℕ) (pos : ∀ v, 0 < h v) (bh : ∀ v, h v ≤ d)
    (inc : ∀ {u v}, F.anc u v → h u < h v)
    (G : BlockVertex (pendantWidth (coreWidth q b c : CoreAnchor V E → ℕ)) →
         BlockVertex (pendantWidth (coreWidth q b c : CoreAnchor V E → ℕ)) → Prop)
    (compat : ∀ {u v}, G u v → (attach (coreForest F tip) leafTip).Comp u.1 v.1) :
    Certificate (coverGenerated G) (q+b*d+c+1) :=
  compressedCertificate F tip leafTip q b c d h pos bh inc (coverGenerated G)
    (fun hg => compat (hasseSubsetGenerators G hg))

/-- Immediate parent edges recovered from the ancestor-order certificate.
The parent is the last strict ancestor. -/
def Parent {V : Type*} (F : ForestOrder V) (a b : V) : Prop :=
  F.anc a b ∧ ∀ x, F.anc x b → F.Weak x a

theorem parentUnique {V : Type*} (F : ForestOrder V) {a b c : V}
    (ha : Parent F a c) (hb : Parent F b c) : a = b := by
  rcases ha.2 b hb.1 with he | h
  · exact he.symm
  · rcases hb.2 a ha.1 with he | h'
    · exact he
    · exact False.elim (F.irrefl _ (F.trans h h'))

theorem ancestor_is_parent_path {V : Type*} [Fintype V]
    (F : ForestOrder V) (d : V → ℕ)
    (inc : ∀ {a b}, F.anc a b → d a < d b) {x y : V} :
    F.anc x y ↔ Relation.TransGen (Parent F) x y := by
  classical
  constructor
  · have h : ∀ n, ∀ y, d y = n → F.anc x y → Relation.TransGen (Parent F) x y := by
      intro n
      induction n using Nat.strong_induction_on with
      | h n ih =>
        intro y hy hxy
        let s := Finset.univ.filter (fun a => F.anc a y)
        have hx : x ∈ s := by simp [s,hxy]
        obtain ⟨p, hp, max⟩ := Finset.exists_max_image s d ⟨x,hx⟩
        have ha : F.anc p y := (Finset.mem_filter.mp hp).2
        have hpar : Parent F p y := by
          refine ⟨ha, ?_⟩
          intro z hz
          rcases F.chain hz ha with he | he | he
          · exact Or.inl he
          · exact Or.inr he
          · have hz' : z ∈ s := by simp [s,hz]
            exact False.elim ((not_lt_of_ge (max z hz')) (inc he))
        rcases hpar.2 x hxy with he | hxp
        · exact Relation.TransGen.single (he ▸ hpar)
        · exact Relation.TransGen.tail
            (ih (d p) (by rw [← hy]; exact inc ha) p rfl hxp) hpar
    exact h (d y) y rfl
  · intro path
    induction path with
    | single hp => exact hp.1
    | tail _ hp ih => exact F.trans ih hp.1

/-- Include each source-vertex stalk top among the length-one edge-like
anchors, attached to the last upper petal of its own source vertex. -/
def tipWithVertexStalk {V E : Type*} (tip : E → V) : E ⊕ V → V :=
  Sum.elim tip id

/-- One global chain, r upper petals per source vertex, one stalk-top
per edge or vertex, and one pendant level.  Color petals and other
pendants can be attached below an entire anchor block without increasing
the claimed bound. -/
def sharpCompressedHasseCertificate {V E L : Type*} (F : ForestOrder V)
    (tip : E → V) (leafTip : L → CoreAnchor V (E ⊕ V))
    (r d : ℕ) (h : V → ℕ) (pos : ∀ v, 0 < h v) (bh : ∀ v, h v ≤ d)
    (inc : ∀ {u v}, F.anc u v → h u < h v)
    (G : BlockVertex (pendantWidth
            (coreWidth (2*r+4) r 1 : CoreAnchor V (E ⊕ V) → ℕ)) →
         BlockVertex (pendantWidth
            (coreWidth (2*r+4) r 1 : CoreAnchor V (E ⊕ V) → ℕ)) → Prop)
    (compat : ∀ {u v}, G u v →
      (attach (coreForest F (tipWithVertexStalk tip)) leafTip).Comp u.1 v.1) :
    Certificate (coverGenerated G) (r*d+2*r+6) := by
  have he : 2*r+4+r*d+1+1 = r*d+2*r+6 := by omega
  rw [← he]
  exact compressedHasseCertificate F (tipWithVertexStalk tip) leafTip (2*r+4) r 1 d
    h pos bh inc G compat

end TreedepthCompressionForest

#print axioms TreedepthCompressionForest.blockCertificate
#print axioms TreedepthCompressionForest.hasseSubsetGenerators

#print axioms TreedepthCompressionForest.compressedCertificate

#print axioms TreedepthCompressionForest.compressedHasseCertificate

#print axioms TreedepthCompressionForest.parentUnique
#print axioms TreedepthCompressionForest.ancestor_is_parent_path

#print axioms TreedepthCompressionForest.sharpCompressedHasseCertificate
