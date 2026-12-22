import URMTerm

namespace URMPortEncoding
open URMCliquePorts
variable {V L : Type*} {G M : V → V → Prop} {A B : Set V} {a b : V → L}

def Free (M : V → V → Prop) (A : Set V) (x : V) :=
  x ∈ A ∧ ∀ y ∈ A, ¬ M x y

def Ports (M : V → V → Prop) (A : Set V) (a : V → L) :=
  Set.InjOn a {x | Free M A x}

def Record (M : V → V → Prop) (A B : Set V) (a b : V → L) (i j : L) :=
  ∃ x ∈ A, ∃ y ∈ B, M x y ∧ a x = i ∧ b y = j

def Partial (R : L → L → Prop) :=
  ∀ ⦃i j k l⦄, R i j → R k l → (i = k ↔ j = l)

def Side (M : V → V → Prop) (A B : Set V) (a b : V → L) :=
  Ports M A a ∧ (∀ x ∈ A, ∀ y ∈ B, M x y → Free M A x) ∧
    Partial (Record M A B a b)

/-- A fork can reconstruct each crossing bit using just child interiors
and the label record. No search over candidate crossing edges is needed. -/
theorem cross_iff (h : Side M A B a b) (k : Side M B A b a)
    (sym : ∀ ⦃x y⦄, M x y → M y x) {x y} (hx : x ∈ A) (hy : y ∈ B) :
    M x y ↔ Free M A x ∧ Free M B y ∧ Record M A B a b (a x) (b y) := by
  constructor
  · intro e
    exact ⟨h.2.1 x hx y hy e, k.2.1 y hy x hx (sym e), x,hx,y,hy,e,rfl,rfl⟩
  · rintro ⟨fx,fy,u,hu,v,hv,e,i,j⟩
    have ex : u = x := h.1 (h.2.1 u hu v hv e) fx i
    have ey : v = y := k.1 (k.2.1 v hv u hu (sym e)) fy j
    exact ex ▸ ey ▸ e

def Functional (M : V → V → Prop) (A : Set V) :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, M x y → M x z → y = z

theorem side_functional (h : Side M A B a b) (k : Side M B A b a)
    (sym : ∀ ⦃x y⦄, M x y → M y x) (ih : Functional M A)
    {x} (hx : x ∈ A) : ∀ y ∈ A ∪ B, ∀ z ∈ A ∪ B, M x y → M x z → y = z := by
  intro y hy z hz e f
  rcases hy with hy | hy <;> rcases hz with hz | hz
  · exact ih x hx y hy z hz e f
  · exact (h.2.1 x hx z hz f |>.2 y hy e).elim
  · exact (h.2.1 x hx y hy e |>.2 z hz f).elim
  · exact k.1 (k.2.1 y hy x hx (sym e)) (k.2.1 z hz x hx (sym f))
      ((h.2.2 (i := a x) (j := b y) (k := a x) (l := b z)
        ⟨x,hx,y,hy,e,rfl,rfl⟩ ⟨x,hx,z,hz,f,rfl,rfl⟩).mp rfl)

variable {D : Set V → (V → L) → Prop}

/-- M is a relational witness. Each subtree reads only its internal square. -/
def Run (M : V → V → Prop) : {A : Set V} → Parse G L D A → Code L → Prop
  | _, .leaf _, .leaf => True
  | _, @Parse.fork _ _ _ _ A B a b _ _ _ l r, .fork R u v =>
    R = Record M A B a b ∧ Side M A B a b ∧ Side M B A b a ∧ Run M l u ∧ Run M r v
  | _, _, _ => False

variable {c : Code L} {p : V → V}

theorem run_functional (sym : ∀ ⦃x y⦄, M x y → M y x)
    (t : Parse G L D A) (h : Run M t c) : Functional M A := by
  induction t generalizing c with
  | leaf small => exact fun _ _ _ i _ j _ _ => small i j
  | @fork A B a b ca cb d l r il ir =>
    cases c with
    | leaf => simp [Run] at h
    | fork R u v =>
      simp only [Run] at h
      obtain ⟨_,s,k,i,j⟩ := h
      intro x hx
      rcases hx with hx | hx
      · exact side_functional s k sym (il i) hx
      · rw [Set.union_comm]
        exact side_functional k s sym (ir j) hx

def Graph (p : V → V) (x y : V) := p x = y

theorem free_graph (p : V → V) (A : Set V) (x : V) :
    Free (Graph p) A x ↔ OpenAt p A x := by
  exact and_congr_right fun _ => ⟨fun h i => h _ i rfl,
    fun h y i e => h ((show p x = y from e).symm ▸ i)⟩

theorem side_graph (hp : Bounded G L D p) (ca : D A a) (cb : D B b)
    (d : Disjoint A B) : Side (Graph p) A B a b := by
  refine ⟨?_, ?_, fun _ _ _ _ e f => partial_pairing hp ca cb d e f⟩
  · simp only [Ports, free_graph]
    exact hp.2 A a ca
  · intro x hx y hy e
    apply (free_graph ..).mpr
    exact ⟨hx, fun h => Set.disjoint_left.mp d h ((show p x = y from e).symm ▸ hy)⟩

theorem run_encode (hp : Bounded G L D p) (t : Parse G L D A) :
    Run (Graph p) t (encode p t) := by
  induction t with
  | leaf => simp [encode, Run]
  | fork a b ca cb d _ _ i j =>
    simp only [encode, Run]
    exact ⟨rfl, side_graph hp ca cb d, side_graph hp cb ca d.symm, i, j⟩

theorem run_record (t : Parse G L D A) (h : Run (Graph p) t c) : c = encode p t := by
  induction t generalizing c with
  | leaf => cases c <;> simp_all [Run, encode]
  | fork a b ca cb d l r il ir =>
    cases c with
    | leaf => simp [Run] at h
    | fork R u v =>
      simp only [Run] at h
      rw [encode, h.1, il h.2.2.2.1, ir h.2.2.2.2]
      rfl

structure Complete (G M : V → V → Prop) : Prop where
  sym : ∀ ⦃x y⦄, M x y → M y x
  loopless : ∀ x, ¬ M x x
  total : ∀ x, ∃ y, M x y
  edge : ∀ ⦃x y⦄, M x y → G x y

theorem Complete.toMate (full : Complete G M) (f : Functional M Set.univ) :
    ∃ p, IsMatching G p ∧ M = Graph p := by
  choose p hp using full.total
  have eq : M = Graph p := by
    funext x y
    apply propext
    exact ⟨fun e => f x trivial _ trivial y trivial (hp x) e,
      fun e => (show p x = y from e) ▸ hp x⟩
  refine ⟨p, ⟨?_, ?_, fun x => full.edge (hp x)⟩, eq⟩
  · intro x
    exact f _ trivial _ trivial _ trivial (hp (p x)) (full.sym (hp x))
  · intro x e
    have k := hp x
    rw [e] at k
    exact full.loopless x k

theorem realize (t : Parse G L D Set.univ) (h : Run M t c) (full : Complete G M) :
    ∃ p, IsMatching G p ∧ M = Graph p ∧ c = encode p t := by
  obtain ⟨p,hp,rfl⟩ := full.toMate (run_functional full.sym t h)
  exact ⟨p,hp,rfl,run_record t h⟩

theorem complete_graph (hp : IsMatching G p) : Complete G (Graph p) := by
  refine ⟨?_, hp.ne, fun x => ⟨p x,rfl⟩, ?_⟩
  · intro x y e
    rw [Graph] at e
    subst y
    exact hp.inv x
  · intro x y e
    exact (show p x = y from e) ▸ hp.edge x

def Only (G M : V → V → Prop) :=
  ∀ N, Complete G N → Functional N Set.univ → N = M

def Accepted (t : Parse G L D Set.univ) (c : Code L) :=
  ∃ M, Run M t c ∧ Complete G M ∧ Only G M

def UniqueMate (G : V → V → Prop) (p : V → V) :=
  IsMatching G p ∧ ∀ q, IsMatching G q → q = p

theorem accepted_iff [DecidableEq V] (sym : ∀ ⦃x y⦄, G x y → G y x)
    (t : Parse G L (Cut G) Set.univ) :
    Accepted t c ↔ ∃ p, UniqueMate G p ∧ c = encode p t := by
  constructor
  · rintro ⟨M,h,full,only⟩
    obtain ⟨p,hp,rfl,e⟩ := realize t h full
    refine ⟨p, ⟨hp, ?_⟩, e⟩
    intro q hq
    have eq := only _ (complete_graph hq)
      (fun _ _ _ _ _ _ i j => Eq.trans (Eq.symm i) j)
    funext x
    exact (show Graph p x (q x) from eq ▸ (show Graph q x (q x) from rfl)).symm
  · rintro ⟨p,⟨hp,uniq⟩,rfl⟩
    refine ⟨Graph p, run_encode (unique_bounded sym hp (fun _ _ e => e) uniq) t,
      complete_graph hp, ?_⟩
    intro N hn f
    obtain ⟨q,m,rfl⟩ := hn.toMate f
    rw [uniq q m]

theorem accepted_bijective [DecidableEq V] (sym : ∀ ⦃x y⦄, G x y → G y x)
    (t : Parse G L (Cut G) Set.univ) :
    Set.BijOn (fun p => encode p t) (UniqueMate G) (Accepted t) := by
  refine ⟨fun p hp => (accepted_iff sym t).mpr ⟨p,hp,rfl⟩, ?_, ?_⟩
  · intro p hp q hq _
    exact (hp.2 q hq.1).symm
  · intro c hc
    obtain ⟨p,hp,e⟩ := (accepted_iff sym t).mp hc
    exact ⟨p,hp,e.symm⟩

end URMPortEncoding
