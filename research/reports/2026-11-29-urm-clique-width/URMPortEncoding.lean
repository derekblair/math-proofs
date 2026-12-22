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
    rw [ih.2.2.1, ih.2.2.2 z hz hn]

/-- Work on the induced active universe. Restricting a cut to this
universe allows empty subterms. -/
def Cut (G : V → V → Prop) (S : Set V) (a : V → L) :=
  ∃ b, Context S a Set.univ b G

def OpenAt (p : V → V) (S : Set V) (x : V) := x ∈ S ∧ p x ∉ S

theorem port [DecidableEq V] (sym : Symmetric G) {p : V → V}
    (hp : IsMatching G p) (uniq : ∀ q, IsMatching G q → q = p)
    (cut : Cut G S a) : Set.InjOn a {x | OpenAt p S x} := by
  obtain ⟨_,h⟩ := cut
  intro x hx y hy e
  exact twin_ports sym hp uniq S hx.1 hy.1 hx.2 hy.2
    (fun z => (outside h hx.1 hy.1 e).2.2.2 z (Set.mem_univ z))

end URMPortEncoding
