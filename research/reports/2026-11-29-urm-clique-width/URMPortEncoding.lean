import URMCliquePorts

namespace URMPortEncoding
open URMCliquePorts
variable {V L : Type*}

/-- The ancestor path above a subterm. Edges are read only on the current
support. A sibling may be attached on either side of a disjoint union. -/
inductive Context (S : Set V) (a : V → L) :
    Set V → (V → L) → (V → V → Prop) → Prop where
  | start (E) : Context S a S a E
  | union {T b E} (prev : Context S a T b E) (U : Set V) (d : Disjoint T U)
      (c : V → L) (keep : ∀ x ∈ T, c x = b x) (F : V → V → Prop) :
      Context S a (T ∪ U) c (fun x y =>
        (x ∈ T ∧ y ∈ T ∧ E x y) ∨ (x ∈ U ∧ y ∈ U ∧ F x y))
  | rename {T b E} (prev : Context S a T b E) (f : L → L) :
      Context S a T (f ∘ b) E
  | join {T b E} (prev : Context S a T b E) (R : L → L → Prop) :
      Context S a T b (fun x y => E x y ∨ R (b x) (b y))

variable {S T : Set V} {a b : V → L} {G : V → V → Prop}

theorem outside (h : Context S a T b G) {x y : V}
    (hx : x ∈ S) (hy : y ∈ S) (he : a x = a y) :
    x ∈ T ∧ y ∈ T ∧ b x = b y ∧ ∀ z ∈ T, z ∉ S → (G x z ↔ G y z) := by
  induction h with
  | start => exact ⟨hx, hy, he, fun _ hz hn => (hn hz).elim⟩
  | @union A _ _ _ U d c keep F ih =>
    obtain ⟨i,j,e,r⟩ := ih
    refine ⟨Or.inl i, Or.inl j, (keep x i).trans (e.trans (keep y j).symm), ?_⟩
    intro z _ hn
    have nx := Set.disjoint_left.mp d i
    have ny := Set.disjoint_left.mp d j
    by_cases hz : z ∈ A
    · simp [i,j,nx,ny,hz,r z hz hn]
    · simp [nx,ny,hz]
  | rename _ f ih => exact ⟨ih.1, ih.2.1, congrArg f ih.2.2.1, ih.2.2.2⟩
  | join _ R ih =>
    refine ⟨ih.1, ih.2.1, ih.2.2.1, ?_⟩
    intro z hz hn
    simp only [ih.2.2.1, ih.2.2.2 z hz hn]

/-- Work on the induced active universe. Restricting a cut to this
universe allows empty subterms. -/
def Cut (G : V → V → Prop) (S : Set V) (a : V → L) :=
  ∃ b, Context S a Set.univ b G

def OpenAt (p : V → V) (S : Set V) (x : V) := x ∈ S ∧ p x ∉ S

theorem port [DecidableEq V] (sym : ∀ ⦃x y⦄, G x y → G y x) {p : V → V}
    (hp : IsMatching G p) (uniq : ∀ q, IsMatching G q → q = p)
    (cut : Cut G S a) : Set.InjOn a {x | OpenAt p S x} := by
  obtain ⟨_,h⟩ := cut
  intro x hx y hy e
  exact twin_ports sym hp uniq S hx.1 hy.1 hx.2 hy.2
    (fun z => (outside h hx.1 hy.1 e).2.2.2 z (Set.mem_univ z))


/-- Binary skeleton after suppressing unary nodes. Each child supplies its
actual cut and its palette immediately before the union. -/
inductive Parse (G : V → V → Prop) (L : Type*) (D : Set V → (V → L) → Prop) : Set V → Type _ where
  | leaf {A} (small : Set.Subsingleton A) : Parse G L D A
  | fork {A B} (a b : V → L) (ca : D A a) (cb : D B b)
      (d : Disjoint A B) (l : Parse G L D A) (r : Parse G L D B) : Parse G L D (A ∪ B)

inductive Code (L : Type*) where
  | leaf
  | fork (pairs : L → L → Prop) (left right : Code L)

def Pairs (p : V → V) (A B : Set V) (a b : V → L) (i j : L) :=
  ∃ x ∈ A, ∃ y ∈ B, p x = y ∧ a x = i ∧ b y = j

variable {D : Set V → (V → L) → Prop}

def encode (p : V → V) : {A : Set V} → Parse G L D A → Code L
  | _, .leaf _ => .leaf
  | _, @Parse.fork _ _ _ _ A B a b _ _ _ l r =>
    .fork (Pairs p A B a b) (encode p l) (encode p r)

def Bounded (G : V → V → Prop) (L : Type*) (D : Set V → (V → L) → Prop) (p : V → V) :=
  IsMatching G p ∧ ∀ (A : Set V) (a : V → L), D A a →
    Set.InjOn a {x | OpenAt p A x}

def Agree (p q : V → V) (A : Set V) :=
  ∀ x ∈ A, ∀ y ∈ A, p x = y ↔ q x = y

variable {p q : V → V} {A B : Set V}

theorem stillOpen (h : Agree p q A) {x : V} (hx : x ∈ A) (out : p x ∉ A) :
    OpenAt q A x :=
  ⟨hx, fun hin => out (((h x hx _ hin).mpr rfl).symm ▸ hin)⟩

theorem recover (hp : Bounded G L D p) (hq : Bounded G L D q)
    (ca : D A a) (cb : D B b) (d : Disjoint A B)
    (ha : Agree p q A) (hb : Agree p q B)
    (e : Pairs p A B a b = Pairs q A B a b)
    {x y} (hx : x ∈ A) (hy : y ∈ B) (h : p x = y) : q x = y := by
  have pair : Pairs q A B a b (a x) (b y) := e ▸
    (show Pairs p A B a b (a x) (b y) from ⟨x,hx,y,hy,h,rfl,rfl⟩)
  obtain ⟨u,hu,v,hv,huv,eu,ev⟩ := pair
  have ux : u = x := hq.2 A a ca
    ⟨hu, by rw [huv]; exact Set.disjoint_right.mp d hv⟩
    (stillOpen ha hx (by rw [h]; exact Set.disjoint_right.mp d hy)) eu
  have vy : v = y := hq.2 B b cb
    ⟨hv, by rw [← huv, hq.1.inv]; exact Set.disjoint_left.mp d hu⟩
    (stillOpen hb hy (by rw [← h, hp.1.inv]; exact Set.disjoint_left.mp d hx)) ev
  exact ux ▸ vy ▸ huv

theorem decode (hp : Bounded G L D p) (hq : Bounded G L D q)
    (t : Parse G L D A) (eq : encode p t = encode q t) : Agree p q A := by
  induction t with
  | leaf small =>
    intro x hx y hy
    rw [small hy hx]
    exact iff_of_false (hp.1.ne x) (hq.1.ne x)
  | @fork A B a b ca cb d l r il ir =>
    simp only [encode, Code.fork.injEq] at eq
    have ha := il eq.2.1
    have hb := ir eq.2.2
    have cross : ∀ x ∈ A, ∀ y ∈ B, p x = y ↔ q x = y := by
      intro x hx y hy
      exact ⟨recover hp hq ca cb d ha hb eq.1 hx hy,
        recover hq hp ca cb d (fun u i v j => (ha u i v j).symm)
          (fun u i v j => (hb u i v j).symm) eq.1.symm hx hy⟩
    intro x hx y hy
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact ha x hx y hy
    · exact cross x hx y hy
    · have flip : ∀ f : V → V, Function.Involutive f → (f x = y ↔ f y = x) := by
        intro f hi
        constructor <;> intro e <;> rw [← e, hi]
      exact (flip p hp.1.inv).trans ((cross y hy x hx).trans (flip q hq.1.inv).symm)
    · exact hb x hx y hy

theorem encode_injective (t : Parse G L D Set.univ) :
    Set.InjOn (fun p => encode p t) {p | Bounded G L D p} := by
  intro p hp q hq e
  funext x
  exact ((decode hp hq t e x (Set.mem_univ _) (p x) (Set.mem_univ _)).mp rfl).symm

theorem count_codes [DecidableEq (Code L)] (t : Parse G L D Set.univ)
    (pool : Finset (V → V)) (ok : ∀ p ∈ pool, Bounded G L D p) :
    (pool.image (fun p => encode p t)).card = pool.card := by
  exact Finset.card_image_of_injOn (fun _ i _ j => encode_injective t (ok _ i) (ok _ j))


theorem unique_bounded [DecidableEq V] (sym : ∀ ⦃x y⦄, G x y → G y x) (hp : IsMatching G p)
    (valid : ∀ A a, D A a → Cut G A a)
    (uniq : ∀ q, IsMatching G q → q = p) : Bounded G L D p :=
  ⟨hp, fun _ _ c => port sym hp uniq (valid _ _ c)⟩

/-- No label is consumed twice on either side of a fork. -/
theorem partial_pairing (hp : Bounded G L D p) (ca : D A a) (cb : D B b)
    (d : Disjoint A B) {i j k l : L} (h : Pairs p A B a b i j)
    (g : Pairs p A B a b k l) : i = k ↔ j = l := by
  obtain ⟨x,hx,y,hy,e,rfl,rfl⟩ := h
  obtain ⟨u,hu,v,hv,f,rfl,rfl⟩ := g
  constructor
  · intro he
    have xu : x = u := hp.2 A a ca
      ⟨hx, by rw [e]; exact Set.disjoint_right.mp d hy⟩
      ⟨hu, by rw [f]; exact Set.disjoint_right.mp d hv⟩ he
    rw [← e, ← f, xu]
  · intro he
    have yv : y = v := hp.2 B b cb
      ⟨hy, by rw [← e, hp.1.inv]; exact Set.disjoint_left.mp d hx⟩
      ⟨hv, by rw [← f, hp.1.inv]; exact Set.disjoint_left.mp d hu⟩ he
    exact congrArg a (hp.1.inv.injective (e.trans (yv.trans f.symm)))

/-- Tag each code by its active set. Different fibers may have different
restricted trees and palettes, with a common label type. -/
theorem count_active [DecidableEq (Set V × Code L)]
    (cuts : ∀ S : Set V, Set S → (S → L) → Prop)
    (trees : ∀ S : Set V, Parse (fun x y : S => G x y) L (cuts S) Set.univ)
    (pool : Finset (Σ S : Set V, S → S))
    (ok : ∀ z ∈ pool, Bounded (fun x y : z.1 => G x y) L (cuts z.1) z.2) :
    (pool.image (fun z => (z.1, encode z.2 (trees z.1)))).card = pool.card := by
  apply Finset.card_image_of_injOn
  rintro ⟨S,m⟩ hm ⟨T,n⟩ hn eq
  obtain ⟨e,c⟩ := Prod.mk.inj eq
  change S = T at e
  subst T
  have h : m = n := encode_injective (trees S) (ok ⟨S,m⟩ hm) (ok ⟨S,n⟩ hn) c
  subst n
  rfl

end URMPortEncoding
