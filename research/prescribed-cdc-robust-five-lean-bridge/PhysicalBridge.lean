import ClosureBridge

namespace MarkedTreeCut.Physical

universe u v
variable {L : Type u}

/-- Individual vertices of the supplied rooted branch, with no quotient
    identifications between repeated occurrences of a leaf mark. -/
def Site : Branch L → Type
  | .leaf _ => Unit
  | .fork x y => Unit ⊕ (Site x ⊕ Site y)

def root : (x : Branch L) → Site x
  | .leaf _ => ()
  | .fork _ _ => .inl ()

def label : (x : Branch L) → Site x → Option L
  | .leaf i, _ => some i
  | .fork _ _, .inl _ => none
  | .fork x _, .inr (.inl s) => label x s
  | .fork _ y, .inr (.inr s) => label y s

def consistent (σ : L → Bool) (x : Branch L) (q : Site x → Bool) : Prop :=
  ∀ s i, label x s = some i → q s = σ i

def arcs : (x : Branch L) → List (Site x × Site x)
  | .leaf _ => []
  | .fork x y =>
    [(root (.fork x y), .inr (.inl (root x))), (root (.fork x y), .inr (.inr (root y)))] ++
    (arcs x).map (fun (a,b) => (.inr (.inl a), .inr (.inl b))) ++
    (arcs y).map (fun (a,b) => (.inr (.inr a), .inr (.inr b)))

def cut {V : Type*} (s : V → Bool) (e : List (V × V)) : Nat :=
  (e.map (fun (a,b) => mismatch (s a) (s b))).sum

theorem cut_append {V : Type*} (s : V → Bool) (e f : List (V × V)) :
    cut s (e ++ f) = cut s e + cut s f := by
  simp [cut]

theorem cut_map {V W : Type*} (g : V → W) (s : W → Bool) (e : List (V × V)) :
    cut s (e.map (fun (a,b) => (g a,g b))) = cut (s ∘ g) e := by
  induction e with
  | nil => rfl
  | cons z e ih => rcases z with ⟨a,b⟩; simp [cut] at ih ⊢; rw [ih]

theorem cut_fork (x y : Branch L) (s : Site (.fork x y) → Bool) :
    cut s (arcs (.fork x y)) =
      cut (fun z => s (.inr (.inl z))) (arcs x) +
      mismatch (s (root (.fork x y))) (s (.inr (.inl (root x)))) +
      (cut (fun z => s (.inr (.inr z))) (arcs y) +
      mismatch (s (root (.fork x y))) (s (.inr (.inr (root y))))) := by
  simp only [arcs,cut_append]
  rw [cut_map (fun a : Site x => ((.inr (.inl a)) : Site (.fork x y))) s (arcs x),
      cut_map (fun a : Site y => ((.inr (.inr a)) : Site (.fork x y))) s (arcs y)]
  simp [cut]
  omega

theorem realizes_of_sites (σ : L → Bool) (x : Branch L) (s : Site x → Bool)
    (hs : consistent σ x s) : Realizes σ x (s (root x)) (cut s (arcs x)) := by
  induction x with
  | leaf i =>
      have h := hs () i rfl
      rw [show s (root (.leaf i)) = σ i from h]
      exact .leaf i
  | fork x y ix iy =>
      rw [cut_fork]
      exact .fork
        (ix _ (fun z i h => hs (.inr (.inl z)) i h))
        (iy _ (fun z i h => hs (.inr (.inr z)) i h)) _

theorem sites_of_realizes (σ : L → Bool) {x : Branch L} {p : Bool} {n : Nat}
    (h : Realizes σ x p n) :
    ∃ s : Site x → Bool, consistent σ x s ∧ s (root x) = p ∧ cut s (arcs x) = n := by
  induction h with
  | leaf i =>
      refine ⟨fun _ => σ i, ?_, rfl, rfl⟩
      intro s j h
      change some i = some j at h
      cases h
      rfl
  | @fork x y a b k l ha hb t iX iY =>
      obtain ⟨sx,hx,ex,cx⟩ := iX
      obtain ⟨sy,hy,ey,cy⟩ := iY
      let s : Site (.fork x y) → Bool
        | .inl _ => t
        | .inr (.inl z) => sx z
        | .inr (.inr z) => sy z
      refine ⟨s,?_,rfl,?_⟩
      · intro z i e
        rcases z with z | (z|z)
        · cases e
        · exact hx z i e
        · exact hy z i e
      · rw [cut_fork]
        change cut sx (arcs x) + mismatch t (sx (root x)) +
          (cut sy (arcs y) + mismatch t (sy (root y))) = _
        rw [cx,cy,ex,ey]

def JoinSite (x y : Branch L) := Site x ⊕ Site y

def joinLabel (x y : Branch L) : JoinSite x y → Option L :=
  Sum.elim (label x) (label y)

def joinArcs (x y : Branch L) : List (JoinSite x y × JoinSite x y) :=
  (arcs x).map (fun (a,b) => (Sum.inl a,Sum.inl b)) ++
  (arcs y).map (fun (a,b) => (Sum.inr a,Sum.inr b)) ++
  [(Sum.inl (root x), Sum.inr (root y))]

def joinConsistent (σ : L → Bool) (x y : Branch L) (q : JoinSite x y → Bool) : Prop :=
  ∀ s i, joinLabel x y s = some i → q s = σ i

def gluedCut (x y : Branch L) (s : JoinSite x y → Bool) : Nat :=
  cut s (joinArcs x y)

theorem gluedCut_split (x y : Branch L) (s : JoinSite x y → Bool) :
    gluedCut x y s = cut (s ∘ Sum.inl) (arcs x) + cut (s ∘ Sum.inr) (arcs y) +
      mismatch (s (Sum.inl (root x))) (s (Sum.inr (root y))) := by
  unfold gluedCut joinArcs
  rw [cut_append,cut_append,cut_map,cut_map]
  simp [cut, Nat.add_assoc]

theorem glued_iff_sites (σ : L → Bool) (x y : Branch L) (n : Nat) :
    GluedRealizes σ x y n ↔
      ∃ s : JoinSite x y → Bool, joinConsistent σ x y s ∧ gluedCut x y s = n := by
  constructor
  · rintro ⟨a,b,k,l,hx,hy,rfl⟩
    obtain ⟨sx,hx,ax,kx⟩ := sites_of_realizes σ hx
    obtain ⟨sy,hy,ay,ky⟩ := sites_of_realizes σ hy
    refine ⟨Sum.elim sx sy, ?_, ?_⟩
    · rintro (p|p) i h
      · exact hx p i h
      · exact hy p i h
    · rw [gluedCut_split]
      change cut sx (arcs x) + cut sy (arcs y) + mismatch (sx (root x)) (sy (root y)) = _
      rw [kx,ky,ax,ay]
  · rintro ⟨s,hs,rfl⟩
    refine ⟨_,_,_,_,realizes_of_sites σ x (s ∘ Sum.inl) ?_,
      realizes_of_sites σ y (s ∘ Sum.inr) ?_,gluedCut_split x y s⟩
    · exact fun p i h => hs (.inl p) i h
    · exact fun p i h => hs (.inr p) i h

/-- The graph's circuit edges are supplied over actual tree vertices. Every
    such edge joins leaves of the same mark; this includes a loop-free graph
    presented with one oriented pair per actual edge. -/
def withinMarks (x y : Branch L) (extra : List (JoinSite x y × JoinSite x y)) : Prop :=
  ∀ e ∈ extra, ∃ i, joinLabel x y e.1 = some i ∧ joinLabel x y e.2 = some i

theorem extra_no_cut (σ : L → Bool) (x y : Branch L) (s : JoinSite x y → Bool)
    (hs : joinConsistent σ x y s) (extra : List (JoinSite x y × JoinSite x y))
    (he : withinMarks x y extra) : cut s extra = 0 := by
  induction extra with
  | nil => rfl
  | cons p extra ih =>
    obtain ⟨i,hi,hj⟩ := he p (by simp)
    have eq := (hs p.1 i hi).trans (hs p.2 i hj).symm
    have ht := ih (fun e h => he e (List.mem_cons_of_mem _ h))
    rcases p with ⟨a,b⟩
    change mismatch (s a) (s b) + cut s extra = 0
    simp [mismatch,eq,ht]

/-- A concrete witness of an original circuit, including distinct vertices and
    counted original edges, all of whose vertices carry a single mark. -/
structure CircuitAt (x y : Branch L) (extra : List (JoinSite x y × JoinSite x y))
    (i : L) where
  size : Nat
  atLeastThree : 3 ≤ size
  vertex : Fin size → JoinSite x y
  inj : Function.Injective vertex
  label_eq : ∀ j, joinLabel x y (vertex j) = some i
  edges : ∀ j : Fin size, let next : Fin size := ⟨(j.val+1)%size, Nat.mod_lt _ (by omega)⟩
    (vertex j, vertex next) ∈ extra ∨ (vertex next, vertex j) ∈ extra

/-- Every original cut with a physical circuit on each side has size ≥4.
    The witnesses are concrete cyclic vertex sequences on the extra edges. -/
def CyclicFloor (x y : Branch L) (extra : List (JoinSite x y × JoinSite x y)) : Prop :=
  ∀ s : JoinSite x y → Bool,
    (∃ i, ∃ w : CircuitAt x y extra i, ∀ j, s (w.vertex j) = false) →
    (∃ i, ∃ w : CircuitAt x y extra i, ∀ j, s (w.vertex j) = true) →
    4 ≤ cut s (joinArcs x y ++ extra)

theorem robust_from_cyclic_floor (x y : Branch L)
    (extra : List (JoinSite x y × JoinSite x y))
    (hm : withinMarks x y extra)
    (circuits : ∀ i, CircuitAt x y extra i)
    (hc : CyclicFloor x y extra) : Robust x y := by
  intro σ nontr n hn
  obtain ⟨s,hs,hn⟩ := (glued_iff_sites σ x y n).mp hn
  obtain ⟨i,j,hh⟩ := nontr
  have indicator (k : L) : ∀ z, s ((circuits k).vertex z) = σ k :=
    fun z => hs _ k ((circuits k).label_eq z)
  have hfalse : ∃ k, ∃ w : CircuitAt x y extra k, ∀ z, s (w.vertex z) = false := by
    cases h : σ i
    · exact ⟨i,circuits i,fun z => (indicator i z).trans h⟩
    · have e : σ j = false := by cases a : σ j <;> simp_all
      exact ⟨j,circuits j,fun z => (indicator j z).trans e⟩
  have htrue : ∃ k, ∃ w : CircuitAt x y extra k, ∀ z, s (w.vertex z) = true := by
    cases h : σ i
    · have e : σ j = true := by cases a : σ j <;> simp_all
      exact ⟨j,circuits j,fun z => (indicator j z).trans e⟩
    · exact ⟨i,circuits i,fun z => (indicator i z).trans h⟩
  have h := hc s hfalse htrue
  rw [cut_append, extra_no_cut σ x y s hs extra hm, Nat.add_zero] at h
  exact hn ▸ h

/-- Physical wire positions on a rooted branch, including its stem.  No
    leaf with the same mark is identified at the wire level. -/
def Wire : Branch L → Type
  | .leaf _ => Unit
  | .fork x y => Unit ⊕ (Wire x ⊕ Wire y)

def stem : (x : Branch L) → Wire x
  | .leaf _ => ()
  | .fork _ _ => .inl ()

variable {C : Type v} [AddCommGroup C] [DecidableEq L]

/-- The incoming edge value equals the sum of outgoing values at every
    internal vertex. For F₂² this is the orientation-independent flow rule. -/
def balanced : (x : Branch L) → (Wire x → C) → Prop
  | .leaf _, _ => True
  | .fork x y, c =>
    c (stem (.fork x y)) = c (.inr (.inl (stem x))) + c (.inr (.inr (stem y))) ∧
    balanced x (fun e => c (.inr (.inl e))) ∧ balanced y (fun e => c (.inr (.inr e)))

def incidenceFlux : (x : Branch L) → (Wire x → C) → L → C
  | .leaf i, c => pointFlux i (c ())
  | .fork x y, c => incidenceFlux x (fun e => c (.inr (.inl e))) +
                     incidenceFlux y (fun e => c (.inr (.inr e)))

theorem flow_iff_wires (x : Branch L) (a : C) (f : L → C) :
    Flow x a f ↔ ∃ c : Wire x → C,
      (∀ e, c e ≠ 0) ∧ balanced x c ∧ c (stem x) = a ∧ incidenceFlux x c = f := by
  constructor
  · intro h
    induction h with
    | @leaf i a ha =>
      exact ⟨fun _ => a, fun _ => ha, trivial, rfl, rfl⟩
    | @fork x y a b f g hx hy hs ix iy =>
      obtain ⟨cx, nx, bx, sx, fx⟩ := ix
      obtain ⟨cy, ny, byy, sy, fy⟩ := iy
      let c : Wire (.fork x y) → C
        | .inl _ => a+b
        | .inr (.inl e) => cx e
        | .inr (.inr e) => cy e
      refine ⟨c, ?_, ?_, rfl, ?_⟩
      · rintro (e | (e|e))
        · exact hs
        · exact nx e
        · exact ny e
      · change a+b = cx (stem x) + cy (stem y) ∧ balanced x cx ∧ balanced y cy
        rw [sx,sy]
        exact ⟨rfl,bx,byy⟩
      · change incidenceFlux x cx + incidenceFlux y cy = _
        rw [fx,fy]
  · rintro ⟨c, hn, hb, rfl, rfl⟩
    induction x with
    | leaf i => exact .leaf i (hn ())
    | fork x y ix iy =>
      obtain ⟨h, hx, hy⟩ := hb
      change c (stem (.fork x y)) =
        c (.inr (.inl (stem x))) + c (.inr (.inr (stem y))) at h
      have hnon : c (.inr (.inl (stem x))) + c (.inr (.inr (stem y))) ≠ 0 :=
        h ▸ hn (stem (.fork x y))
      rw [h]
      exact .fork (ix _ (fun e => hn (.inr (.inl e))) hx)
        (iy _ (fun e => hn (.inr (.inr e))) hy) hnon

/-- Giving both branch wire assignments with equal stem value represents one
    assignment on the glued physical edges: the common wire is counted once.
    Conservation at a contracted circuit is exactly vanishing total flux
    over all leaves with that mark. -/
def PhysicalZero (x y : Branch L) (C : Type v) [AddCommGroup C] [DecidableEq L] : Prop :=
  ∃ cx : Wire x → C, ∃ cy : Wire y → C,
    (∀ e, cx e ≠ 0) ∧ (∀ e, cy e ≠ 0) ∧
    balanced x cx ∧ balanced y cy ∧
    cx (stem x) = cy (stem y) ∧ incidenceFlux x cx + incidenceFlux y cy = 0

theorem zeroJoin_iff_physical (x y : Branch L) : ZeroJoin x y C ↔ PhysicalZero x y C := by
  constructor
  · rintro ⟨a,f,g,hx,hy,hzero⟩
    obtain ⟨cx,nx,bx,sx,fx⟩ := (flow_iff_wires x a f).mp hx
    obtain ⟨cy,ny,byy,sy,fy⟩ := (flow_iff_wires y a g).mp hy
    exact ⟨cx,cy,nx,ny,bx,byy,sx.trans sy.symm,by rw [fx,fy,hzero]⟩
  · rintro ⟨cx,cy,nx,ny,bx,byy,hs,hg⟩
    refine ⟨cx (stem x), incidenceFlux x cx,incidenceFlux y cy, ?_, ?_,hg⟩
    · exact (flow_iff_wires ..).mpr ⟨cx,nx,bx,rfl,rfl⟩
    · exact (flow_iff_wires ..).mpr ⟨cy,ny,byy,hs.symm,rfl⟩

/-- Graph-layer bridge for a supplied marked leaf/internal tree presentation.
    The center theorem for the abstract state space remains an explicit input. -/
theorem physical_from_cyclic_floor
    (solve : ∀ x y : Branch L, Robust x y → ZeroJoin x y C)
    (x y : Branch L) (extra : List (JoinSite x y × JoinSite x y))
    (hmark : withinMarks x y extra) (circuits : ∀ i, CircuitAt x y extra i)
    (hcyc : CyclicFloor x y extra) : PhysicalZero x y C :=
  (zeroJoin_iff_physical x y).mp (solve x y (robust_from_cyclic_floor x y extra hmark circuits hcyc))

/-- Single-copy edge set, with exactly one common edge between the two roots. -/
def JoinWire (x y : Branch L) : Type :=
  Unit ⊕ ({e : Wire x // e ≠ stem x} ⊕ {e : Wire y // e ≠ stem y})

noncomputable def joinLeft (x y : Branch L) (e : Wire x) : JoinWire x y := by
  classical
  exact if h : e = stem x then .inl () else .inr (.inl ⟨e,h⟩)

noncomputable def joinRight (x y : Branch L) (e : Wire y) : JoinWire x y := by
  classical
  exact if h : e = stem y then .inl () else .inr (.inr ⟨e,h⟩)

omit [DecidableEq L] in
theorem joinLeft_stem (x y : Branch L) : joinLeft x y (stem x) = .inl () := by
  classical
  simp [joinLeft]

omit [DecidableEq L] in
theorem joinRight_stem (x y : Branch L) : joinRight x y (stem y) = .inl () := by
  classical
  simp [joinRight]

/-- Local balance and contracted circuit flux on one literal edge function. -/
def LiteralZero (x y : Branch L) (C : Type v) [AddCommGroup C] [DecidableEq L] : Prop :=
  ∃ color : JoinWire x y → C, (∀ e, color e ≠ 0) ∧
    balanced x (color ∘ joinLeft x y) ∧ balanced y (color ∘ joinRight x y) ∧
    incidenceFlux x (color ∘ joinLeft x y) + incidenceFlux y (color ∘ joinRight x y) = 0

theorem literalZero_iff (x y : Branch L) : LiteralZero x y C ↔ PhysicalZero x y C := by
  classical
  constructor
  · rintro ⟨a,ha,bx,byy,hf⟩
    refine ⟨a ∘ joinLeft x y, a ∘ joinRight x y, fun e => ha _, fun e => ha _, bx, byy, ?_,hf⟩
    simp [joinLeft_stem,joinRight_stem]
  · rintro ⟨cx,cy,nx,ny,bx,byy,hstem,hflux⟩
    let a : JoinWire x y → C
      | .inl _ => cx (stem x)
      | .inr (.inl e) => cx e.val
      | .inr (.inr e) => cy e.val
    have hx : a ∘ joinLeft x y = cx := by
      funext e
      by_cases h : e = stem x
      · simp [a,h,joinLeft_stem]
      · simp [a,joinLeft,h]
    have hy : a ∘ joinRight x y = cy := by
      funext e
      by_cases h : e = stem y
      · simpa [a,Function.comp_def,h,joinRight_stem] using hstem
      · simp [a,joinRight,h]
    refine ⟨a, ?_, ?_⟩
    · rintro (e|(e|e))
      · exact nx _
      · exact nx _
      · exact ny _
    · rw [hx,hy]
      exact ⟨bx,byy,hflux⟩

/-- This is the one-edge-function form of the supplied presentation bridge. -/
theorem literal_from_cyclic_floor
    (solve : ∀ x y : Branch L, Robust x y → ZeroJoin x y C)
    (x y : Branch L) (extra : List (JoinSite x y × JoinSite x y))
    (hmark : withinMarks x y extra) (circuits : ∀ i, CircuitAt x y extra i)
    (hcyc : CyclicFloor x y extra) : LiteralZero x y C :=
  (literalZero_iff x y).mpr (physical_from_cyclic_floor solve x y extra hmark circuits hcyc)

#print axioms literalZero_iff
#print axioms literal_from_cyclic_floor

#print axioms flow_iff_wires
#print axioms zeroJoin_iff_physical
#print axioms physical_from_cyclic_floor
#print axioms glued_iff_sites
#print axioms robust_from_cyclic_floor

end MarkedTreeCut.Physical
