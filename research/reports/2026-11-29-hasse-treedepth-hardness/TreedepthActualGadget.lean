import TreedepthCompressionForest

namespace TreedepthActualGadget

open TreedepthCompressionForest

variable {V E : Type*} {r : ℕ}

/-- Arbitrary finite coordinate sets may be supplied for the compressed
sticks and stalk leaves.  There are no edges among leaves of the same group. -/
structure LeafTypes (V E : Type*) (r : ℕ) where
  stick : Fin (r+2) → Type
  color : Fin r → Type
  vertex : V → Type
  edge : E → Type

inductive Leaf (S : LeafTypes V E r) : Type _
  | stick (j : Fin (r+2)) (a : S.stick j)
  | color (i : Fin r) (a : S.color i)
  | lower (v : V) (i : Fin r)
  | vertex (v : V) (a : S.vertex v)
  | edge (e : E) (a : S.edge e)
  | pair (e : E) (i j : Fin r)

abbrev Core (V E : Type*) := CoreAnchor V (E ⊕ V)

def globalTag : Core V E := Sum.inl ()

def upperTag (v : V) : Core V E := Sum.inr (Sum.inl v)

def vertexTag (v : V) : Core V E := Sum.inr (Sum.inr (Sum.inr v))

def edgeTag (e : E) : Core V E := Sum.inr (Sum.inr (Sum.inl e))

def leafTip (S : LeafTypes V E r) : Leaf S → Core V E
  | .stick .. | .color .. => globalTag
  | .lower v _ => upperTag v
  | .vertex v _ => vertexTag v
  | .edge e _ | .pair e _ _ => edgeTag e

abbrev Width (S : LeafTypes V E r) : Core V E ⊕ Leaf S → ℕ :=
  pendantWidth (coreWidth (2*r+4) r 1)

abbrev Node (S : LeafTypes V E r) := BlockVertex (Width S)

def anchor (S : LeafTypes V E r) (i : Fin (r+4)) : Node S :=
  ⟨Sum.inl globalTag, ⟨i.val, by
    change i.val < 2*r+4
    have := i.isLt
    omega⟩⟩

def colorTop (S : LeafTypes V E r) (i : Fin r) : Node S :=
  ⟨Sum.inl globalTag, ⟨r+4+i.val, by
    change r+4+i.val < 2*r+4
    have := i.isLt
    omega⟩⟩

def upper (S : LeafTypes V E r) (v : V) (i : Fin r) : Node S :=
  ⟨Sum.inl (upperTag v), i⟩

def vertexTop (S : LeafTypes V E r) (v : V) : Node S :=
  ⟨Sum.inl (vertexTag v), (0 : Fin 1)⟩

def edgeTop (S : LeafTypes V E r) (e : E) : Node S :=
  ⟨Sum.inl (edgeTag e), (0 : Fin 1)⟩

def pendant (S : LeafTypes V E r) (x : Leaf S) : Node S :=
  ⟨Sum.inr x, (0 : Fin 1)⟩

/-- The precise typed generator arcs: consecutive global anchors, bounded
stick and stalk gadgets, all petal incidences, and the same-color guard. -/
inductive Arc (S : LeafTypes V E r) (left right : E → V) : Node S → Node S → Prop
  | anchorNext (i : ℕ) (h : i+1 < r+4) :
      Arc S left right (anchor S ⟨i,by omega⟩) (anchor S ⟨i+1,h⟩)
  | stickIn (j : Fin (r+2)) (a : S.stick j) :
      Arc S left right (anchor S ⟨j.val,by have := j.isLt; omega⟩)
        (pendant S (.stick j a))
  | stickOut (j : Fin (r+2)) (a : S.stick j) :
      Arc S left right (pendant S (.stick j a))
        (anchor S ⟨j.val+1,by have := j.isLt; omega⟩)
  | colorIn (i : Fin r) (a : S.color i) :
      Arc S left right (anchor S ⟨i.val,by have := i.isLt; omega⟩)
        (pendant S (.color i a))
  | colorEmptyIn (i : Fin r) (h : IsEmpty (S.color i)) :
      Arc S left right (anchor S ⟨i.val,by have := i.isLt; omega⟩) (colorTop S i)
  | colorOwn (i : Fin r) (a : S.color i) :
      Arc S left right (pendant S (.color i a)) (colorTop S i)
  | colorOut (i : Fin r) :
      Arc S left right (colorTop S i)
        (anchor S ⟨i.val+1,by have := i.isLt; omega⟩)
  | vertexIn (v : V) (a : S.vertex v) :
      Arc S left right (anchor S ⟨r, by omega⟩) (pendant S (.vertex v a))
  | vertexEmptyIn (v : V) (h : IsEmpty (S.vertex v)) :
      Arc S left right (anchor S ⟨r, by omega⟩) (vertexTop S v)
  | vertexOwn (v : V) (a : S.vertex v) :
      Arc S left right (pendant S (.vertex v a)) (vertexTop S v)
  | vertexOut (v : V) :
      Arc S left right (vertexTop S v) (anchor S ⟨r+1, by omega⟩)
  | edgeIn (e : E) (a : S.edge e) :
      Arc S left right (anchor S ⟨r+1, by omega⟩) (pendant S (.edge e a))
  | edgeEmptyIn (e : E) (h : IsEmpty (S.edge e)) :
      Arc S left right (anchor S ⟨r+1, by omega⟩) (edgeTop S e)
  | edgeOwn (e : E) (a : S.edge e) :
      Arc S left right (pendant S (.edge e a)) (edgeTop S e)
  | edgeOut (e : E) :
      Arc S left right (edgeTop S e) (anchor S ⟨r+2, by omega⟩)
  | colorLower (v : V) (i : Fin r) :
      Arc S left right (colorTop S i) (pendant S (.lower v i))
  | lowerUpper (v : V) (i : Fin r) :
      Arc S left right (pendant S (.lower v i)) (upper S v i)
  | vertexUpper (v : V) (i : Fin r) :
      Arc S left right (vertexTop S v) (upper S v i)
  | lowerBound (v : V) (i : Fin r) :
      Arc S left right (pendant S (.lower v i)) (anchor S ⟨r+3,by omega⟩)
  | upperBound (v : V) (i : Fin r) :
      Arc S left right (upper S v i) (anchor S ⟨r+3,by omega⟩)
  | edgePair (e : E) (i j : Fin r) :
      Arc S left right (edgeTop S e) (pendant S (.pair e i j))
  | leftPair (e : E) (i j : Fin r) :
      Arc S left right (upper S (left e) i) (pendant S (.pair e i j))
  | rightPair (e : E) (i j : Fin r) :
      Arc S left right (upper S (right e) j) (pendant S (.pair e i j))
  | pairBound (e : E) (i j : Fin r) :
      Arc S left right (pendant S (.pair e i j)) (anchor S ⟨r+3,by omega⟩)
  | sameColorGuard (e : E) (i : Fin r) :
      Arc S left right (anchor S ⟨r+2,by omega⟩) (pendant S (.pair e i i))

def gadgetForest (S : LeafTypes V E r) (F : ForestOrder V) (tip : E → V) :=
  attach (coreForest F (tipWithVertexStalk tip)) (leafTip S)

theorem globalComparable (S : LeafTypes V E r) (F : ForestOrder V) (tip : E → V)
    (a : Core V E ⊕ Leaf S) :
    (gadgetForest S F tip).Weak (Sum.inl globalTag) a := by
  cases a with
  | inl a => cases a with
    | inl x => cases x; exact Or.inl rfl
    | inr x => exact Or.inr True.intro
  | inr x =>
    apply Or.inr
    cases h : leafTip S x with
    | inl z =>
      cases z
      change (coreForest F (tipWithVertexStalk tip)).Weak globalTag (leafTip S x)
      rw [h]
      exact Or.inl rfl
    | inr z =>
      change (coreForest F (tipWithVertexStalk tip)).Weak globalTag (leafTip S x)
      rw [h]
      exact Or.inr True.intro

theorem comparableSymm {A : Type*} (F : ForestOrder A) {a b : A} :
    F.Comp a b → F.Comp b a := by
  rintro ((h|h)|h)
  · exact Or.inl (Or.inl h.symm)
  · exact Or.inr h
  · exact Or.inl (Or.inr h)

theorem gadgetArcCompatible (S : LeafTypes V E r) (F : ForestOrder V)
    (left right tip : E → V)
    (hl : ∀ e, F.Weak (left e) (tip e)) (hr : ∀ e, F.Weak (right e) (tip e))
    {a b : Node S} (h : Arc S left right a b) :
    (gadgetForest S F tip).Comp a.1 b.1 := by
  have globalL (u : Core V E ⊕ Leaf S) :
      (gadgetForest S F tip).Comp (Sum.inl globalTag) u :=
    Or.inl (globalComparable S F tip u)
  have globalR (u : Core V E ⊕ Leaf S) :
      (gadgetForest S F tip).Comp u (Sum.inl globalTag) :=
    comparableSymm _ (globalL u)
  have pendantL (x : Leaf S) :
      (gadgetForest S F tip).Comp (Sum.inl (leafTip S x)) (Sum.inr x) :=
    Or.inl (Or.inr (pendantAncestor _ _ x))
  have pendantR (x : Leaf S) :
      (gadgetForest S F tip).Comp (Sum.inr x) (Sum.inl (leafTip S x)) :=
    comparableSymm _ (pendantL x)
  cases h <;> first
  | apply globalL
  | apply globalR
  | apply pendantL
  | apply pendantR
  | exact Or.inl (Or.inr (Or.inl rfl))
  | apply Or.inr
    apply vertexEdgeAncestor
    exact Or.inl rfl
  | apply Or.inl
    apply Or.inr
    apply Or.inr
    apply vertexEdgeAncestor
    first | apply hl | apply hr

/-- The exact typed compressed Eiben-style construction has sharp
Hasse-depth certificate, with no generator-compatibility premise. -/
def actualCertificate (S : LeafTypes V E r) (F : ForestOrder V)
    (left right tip : E → V)
    (hl : ∀ e, F.Weak (left e) (tip e)) (hr : ∀ e, F.Weak (right e) (tip e))
    (d : ℕ) (rank : V → ℕ) (pos : ∀ v, 0 < rank v) (bound : ∀ v, rank v ≤ d)
    (inc : ∀ {u v}, F.anc u v → rank u < rank v) :
    Certificate (coverGenerated (Arc S left right)) (r*d+2*r+6) :=
  sharpCompressedHasseCertificate F tip (leafTip S) r d rank pos bound inc _
    (fun h => gadgetArcCompatible S F left right tip hl hr h)

end TreedepthActualGadget

#print axioms TreedepthActualGadget.gadgetArcCompatible
#print axioms TreedepthActualGadget.actualCertificate
