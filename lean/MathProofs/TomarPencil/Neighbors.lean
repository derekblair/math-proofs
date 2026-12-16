import MathProofs.TomarPencil.Sieve

/-! Work on abstract boards. The six edges incident with any zero count
its three packet degrees, and an inadmissible endpoint sum forces ownership. -/
namespace TomarPencil.Board
open Finset
variable {P L : Type*} [DecidableEq P] [DecidableEq L] {B : Board P L}
variable {x y : P} {U V : Finset P} {p q : Fin 3} {l : L}

def incident (B : Board P L) (x : P) (p) := (B.grid p).filter fun l => x ∈ B.ends l

omit [DecidableEq L] in
theorem Valid.apart_parts (h : B.Valid) (hu : U ∈ B.parts) (hv : V ∈ B.parts)
    (hx : x ∈ U) (hy : x ∈ V) : U = V :=
  (h.split _ ((h.part _ hu).2 hx)).unique ⟨hu,hx⟩ ⟨hv,hy⟩

omit [DecidableEq L] in
theorem Valid.cross (h : B.Valid) (hu : U ∈ B.parts) (hx : x ∈ U) (hy : y ∈ B.Z \ U) :
    x ≠ y ∧ B.Cross x y := by
  have t := (mem_sdiff.mp hy).2
  exact ⟨fun e => t (e ▸ hx),fun _ hv hz => h.apart_parts hu hv hx hz ▸ t⟩

omit [DecidableEq L] in
theorem Valid.ends_eq (h : B.Valid) (hl : l ∈ B.grid p) (hx : x ∈ B.ends l)
    (hy : y ∈ B.ends l) (ne : x ≠ y) : B.ends l = {x,y} :=
  (eq_of_subset_of_card_le (insert_subset hx (singleton_subset_iff.mpr hy))
    (by rw [(h.edge _ _ hl).1]; simp [ne])).symm

omit [DecidableEq L] in
theorem Valid.neighbor (h : B.Valid) (hu : U ∈ B.parts) (hx : x ∈ U) (hl : l ∈ B.incident x p) :
    (B.ends l ∩ (B.Z \ U)).card = 1 := by
  obtain ⟨hl,hxl⟩ := mem_filter.mp hl
  obtain ⟨n,s,c⟩ := h.edge p _ hl
  obtain ⟨y,hy,ne⟩ := exists_mem_ne (show 1 < (B.ends l).card by omega) x
  have k := c x hxl y hy ne.symm _ hu hx
  have e : B.ends l ∩ (B.Z \ U) = {y} := by
    rw [h.ends_eq hl hxl hy ne.symm]
    ext z
    simp only [mem_inter,mem_insert,mem_singleton,mem_sdiff]
    exact ⟨fun ⟨t,_,a⟩ => t.resolve_left (by rintro rfl; contradiction),
      by rintro rfl; exact ⟨Or.inr rfl,s hy,k⟩⟩
  rw [e,card_singleton]

theorem Valid.six (h : B.Valid) (hx : x ∈ B.Z) : ∑ p, degree (B.grid p) B.ends x = 6 := by
  obtain ⟨U,⟨hu,a⟩,_⟩ := h.split x hx
  have s : (↑(univ : Finset (Fin 3)) : Set (Fin 3)).PairwiseDisjoint (B.incident x) := by
    intro p _ q _ ne
    exact disjoint_left.mpr fun l hl hm => ne (h.index p q l (mem_filter.mp hl).1 (mem_filter.mp hm).1)
  have one (y) (hy : y ∈ B.Z \ U) : ∃! l, l ∈ univ.biUnion (B.incident x) ∧ y ∈ B.ends l := by
    obtain ⟨ne,c⟩ := h.cross hu a hy
    obtain ⟨l,⟨⟨p,hl⟩,u,v⟩,t⟩ := h.complete x hx y (mem_sdiff.mp hy).1 ne c
    refine ⟨l,⟨mem_biUnion.mpr ⟨p,mem_univ _,mem_filter.mpr ⟨hl,u⟩⟩,v⟩,?_⟩
    rintro m ⟨hm,b⟩
    obtain ⟨q,_,k⟩ := mem_biUnion.mp hm
    exact t m ⟨⟨q,(mem_filter.mp k).1⟩,(mem_filter.mp k).2,b⟩
  have k := sum_hits _ B.ends _ 1 one (by
    intro l hl
    obtain ⟨p,_,hp⟩ := mem_biUnion.mp hl
    exact h.neighbor hu a hp)
  rw [card_biUnion s,mul_one,card_sdiff_of_subset (h.part _ hu).2,
    h.zeros,(h.part _ hu).1] at k
  exact k

theorem Sieved.three (h : B.Sieved) (hx : x ∈ B.Z) : ∑ p, B.deficit p x = 3 := by
  have u := sum_congr (s₁ := univ) rfl (fun p _ => h.degree_eq p _ hx)
  rw [sum_add_distrib,h.valid.six hx] at u
  simp at u
  omega

theorem Sieved.forced (h : B.Sieved) (hu : U ∈ B.parts) (hx : x ∈ U) (hy : y ∈ B.Z \ U)
    (t : B.deficit p x + B.deficit p y = 0 ∨ 3 < B.deficit p x + B.deficit p y) :
    ∃ l ∈ B.incident x p, y ∈ B.ends l := by
  obtain ⟨ne,c⟩ := h.valid.cross hu hx hy
  obtain ⟨l,⟨⟨q,hl⟩,a,b⟩,_⟩ := h.valid.complete x ((h.valid.part _ hu).2 hx)
    y (mem_sdiff.mp hy).1 ne c
  have e : q = p := by
    by_contra n
    have k := h.bounds q p n _ hl
    rw [h.valid.ends_eq hl a b ne,sum_insert (by simp [ne]),sum_singleton] at k
    omega
  exact ⟨l,mem_filter.mpr ⟨e ▸ hl,a⟩,b⟩

end TomarPencil.Board
