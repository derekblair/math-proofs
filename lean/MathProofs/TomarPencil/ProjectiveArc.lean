import MathProofs.TomarPencil.Subplane
import Mathlib.Combinatorics.Configuration

/-! From finite projective planes to the secant data of page 1. -/
namespace TomarPencil.Ambient
open Configuration Finset
open scoped Classical
noncomputable section

variable {P L : Type*} [Membership P L]

/-- The points of a set on an ambient line. -/
def traceOn (X : Finset P) (l : L) := X.filter (· ∈ l)

@[simp] theorem mem_traceOn {X : Finset P} {l : L} {p : P} :
    p ∈ traceOn X l ↔ p ∈ X ∧ p ∈ l := mem_filter

theorem trace_eq [Fintype P] (X : Finset P) (l : L) :
    traceOn univ l ∩ X = traceOn X l := by
  ext p
  simp [and_comm]

/-- The line condition for a maximal arc of degree four. -/
def ZeroOrFour (L : Type*) [Membership P L] (K : Finset P) : Prop :=
  ∀ l : L, (traceOn K l).card = 0 ∨ (traceOn K l).card = 4

/-- The only facts needed about a subplane of order three. -/
def OrderThreeTraces (L : Type*) [Membership P L] (X : Finset P) : Prop :=
  X.card = 13 ∧ ∀ l : L, 2 ≤ (traceOn X l).card → (traceOn X l).card = 4

variable [ProjectivePlane P L]

theorem line_size [Fintype P] [Finite L] (l : L) :
    (traceOn (univ : Finset P) l).card = ProjectivePlane.order P L + 1 := by
  have h := ProjectivePlane.pointCount_eq P l
  rwa [pointCount, Nat.card_eq_fintype_card, Fintype.card_subtype] at h

/-- The point image of any incidence embedding of an order-three plane
has the requisite traces. The four source planes can be chosen separately. -/
theorem traces_of_embedding {Q M : Type*} [Membership Q M] [ProjectivePlane Q M]
    [Fintype Q] [Finite M] (ord : ProjectivePlane.order Q M = 3)
    (f : Q ↪ P) (g : M → L) (inc : ∀ q m, f q ∈ g m ↔ q ∈ m) :
    OrderThreeTraces L (univ.image f) := by
  constructor
  · rw [card_image_of_injective _ f.injective, card_univ, ProjectivePlane.card_points Q M, ord]
    decide
  intro l two
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp two
  obtain ⟨hx,xl⟩ := mem_traceOn.mp hx
  obtain ⟨hy,yl⟩ := mem_traceOn.mp hy
  obtain ⟨a,_,rfl⟩ := mem_image.mp hx
  obtain ⟨b,_,rfl⟩ := mem_image.mp hy
  obtain ⟨m,⟨am,bm⟩,_⟩ := HasLines.existsUnique_line Q M a b
    (fun e => ne (congrArg f e))
  have eq := (HasLines.existsUnique_line P L _ _ ne).unique
    ⟨xl,yl⟩ ⟨(inc a m).mpr am,(inc b m).mpr bm⟩
  have e : traceOn (univ.image f) l = (traceOn univ m).image f := by
    subst l
    ext p
    simp only [mem_traceOn, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨⟨q,rfl⟩,hq⟩
      exact ⟨q,(inc q m).mp hq,rfl⟩
    rintro ⟨q,hq,rfl⟩
    exact ⟨⟨q,rfl⟩,(inc q m).mpr hq⟩
  rw [e, card_image_of_injective _ f.injective, line_size, ord]

variable [Fintype P] [Fintype L] {K : Finset P}

/-- Each of the thirteen lines through an arc point accounts for three
other points. Thus the size of the arc is a consequence of the line condition. -/
theorem arc_size (ord : ProjectivePlane.order P L = 12)
    (hne : K.Nonempty) (arc : ZeroOrFour L K) : K.card = 40 := by
  obtain ⟨p,hp⟩ := hne
  let pencil := (univ : Finset L).filter (p ∈ ·)
  have n : pencil.card = 13 := by
    have h := ProjectivePlane.lineCount_eq L p
    rwa [lineCount, Nat.card_eq_fintype_card, Fintype.card_subtype, ord] at h
  have hit (q) (hq : q ∈ K.erase p) :
      ∃! l, l ∈ pencil ∧ q ∈ traceOn univ l := by
    simpa only [pencil,mem_filter,mem_traceOn,mem_univ,true_and] using
      HasLines.existsUnique_line P L p q (mem_erase.mp hq).1.symm
  have three (l) (hl : l ∈ pencil) : (traceOn univ l ∩ K.erase p).card = 3 := by
    have h : p ∈ traceOn K l := mem_traceOn.mpr ⟨hp,(mem_filter.mp hl).2⟩
    rw [inter_erase,trace_eq,card_erase_of_mem h,(arc l).resolve_left (card_ne_zero_of_mem h)]
  have t := sum_hits pencil (traceOn univ) (K.erase p) 3 hit three
  rw [n,card_erase_of_mem hp] at t
  omega

/-- Restrict the ambient incidence relation to the lines meeting the arc. -/
def secants (ord : ProjectivePlane.order P L = 12)
    (hne : K.Nonempty) (arc : ZeroOrFour L K) : Arc P L where
  K := K
  sec := univ.filter fun l => (traceOn K l).Nonempty
  pts := traceOn univ
  size := arc_size ord hne arc
  length := by
    intro l _
    rw [line_size,ord]
  four := by
    intro l hl
    rw [trace_eq]
    exact (arc l).resolve_left (card_pos.mpr (mem_filter.mp hl).2).ne'
  join := by
    intro p hp q ne
    obtain ⟨l,⟨a,b⟩,u⟩ := HasLines.existsUnique_line P L p q ne
    refine ⟨l,⟨mem_filter.mpr ⟨mem_univ _,p,mem_traceOn.mpr ⟨hp,a⟩⟩,
      mem_traceOn.mpr ⟨mem_univ _,a⟩,mem_traceOn.mpr ⟨mem_univ _,b⟩⟩,?_⟩
    rintro m ⟨_,c,d⟩
    exact u m ⟨(mem_traceOn.mp c).2,(mem_traceOn.mp d).2⟩
  meet := by
    intro l _ m _ ne
    simpa only [mem_traceOn,mem_univ,true_and] using HasPoints.existsUnique_point P L l m ne

theorem closed (ord : ProjectivePlane.order P L = 12) (hne : K.Nonempty)
    (arc : ZeroOrFour L K) {X : Finset P} (sub : X ⊆ K) (plane : OrderThreeTraces L X) :
    (secants ord hne arc).Closed X := by
  refine ⟨sub,plane.1,?_⟩
  intro l hl h
  change 2 ≤ (traceOn univ l ∩ X).card at h
  rw [trace_eq] at h
  have eq : traceOn X l = (secants ord hne arc).block l := by
    apply eq_of_subset_of_card_le
    · change traceOn X l ⊆ traceOn univ l ∩ K
      rw [trace_eq]
      exact filter_subset_filter _ sub
    rw [Arc.block_card _ hl,plane.2 l h]
  rw [← eq]
  exact filter_subset _ _

end
end TomarPencil.Ambient
