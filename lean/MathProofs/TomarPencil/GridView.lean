import MathProofs.TomarPencil.LinkTest
import Mathlib.Data.Fintype.EquivFin

/-! Put a chosen zero on the main diagonal. The same coordinates label
all the other endpoints and the link counts, without assumptions about
the types of the original zero or line names. -/
namespace TomarPencil.Board
open Finset Tiles
variable {P L : Type*} [DecidableEq P] [DecidableEq L]
variable {B : Board P L} {p : Fin 3} {x y : P} {l m : L}

structure View (B : Board P L) (p : Fin 3) (x : P) where
  cell : Cell → L
  inj : Function.Injective cell
  grid : B.grid p = univ.image cell
  diag : ∀ i, main i = true ↔ x ∈ B.ends (cell i)
  post : ∀ i j, far i j = true ↔ Disjoint (B.posts (cell i)) (B.posts (cell j))

omit [DecidableEq L] in
theorem Valid.post_disjoint (h : B.Valid) (hl : l ∈ B.grid p) (hm : m ∈ B.grid p)
    (ne : l ≠ m) (a : x ∈ B.ends l) (b : x ∈ B.ends m) : Disjoint (B.posts l) (B.posts m) := by
  apply disjoint_left.mpr
  intro u s t
  obtain ⟨_,r⟩ := h.post_in hl s
  exact disjoint_left.mp (h.matching _ _ _ r _ hl _ hm ne s t) a b

/-- The two post orders inducing this view. -/
def View.Axes (V : B.View p x) : Prop :=
  ∃ u v : Fin 3 → P, Function.Injective u ∧ Function.Injective v ∧
    (∀ i, u i ∈ B.pool p false) ∧ (∀ i, v i ∈ B.pool p true) ∧
    ∀ i, B.posts (V.cell i) = {u (row i),v (col i)}

def atDiagonal (i : Fin 3) : Cell := ⟨4*i.val,by omega⟩

theorem Sieved.arranged (h : B.Sieved) (hx : x ∈ B.Z) (z : B.deficit p x = 0)
    (e : Fin 3 ≃ ↥(B.incident x p)) :
    ∃ V : B.View p x, V.Axes ∧ ∀ i, V.cell (atDiagonal i) = (e i).val := by
  have d := h.diagonal hx z
  have inc (k : Fin 3) := (e k).property
  choose u hu v hv eq using fun k => h.valid.coords (d.sub (inc k))
  have uv (i j) : u i ≠ v j :=
    fun t => Bool.false_ne_true (h.valid.apart _ _ _ _ _ (hu i) (t.symm ▸ hv j)).2
  have sep (i j) (ne : i ≠ j) :=
    d.unique _ (inc i) _ (inc j) (fun t => ne (e.injective (Subtype.ext t)))
  have ui : Function.Injective u := by
    intro i j t
    by_contra n
    have a := sep i j n
    rw [eq,eq] at a
    exact disjoint_left.mp a (mem_insert_self _ _) (mem_insert.mpr (Or.inl t))
  have vi : Function.Injective v := by
    intro i j t
    by_contra n
    have a := sep i j n
    rw [eq,eq] at a
    exact disjoint_left.mp a (mem_insert_of_mem (mem_singleton_self _))
      (mem_insert_of_mem (mem_singleton.mpr t))
  choose f hf using fun i : Cell => (h.valid.square p _ (hu (row i)) _ (hv (col i))).exists
  have posts (i) : B.posts (f i) = {u (row i),v (col i)} :=
    (eq_of_subset_of_card_le (insert_subset (hf i).2.1 (singleton_subset_iff.mpr (hf i).2.2))
      (by rw [(h.valid.coordinates _ _ (hf i).1).1]; simp [uv])).symm
  have inj : Function.Injective f := by
    intro i j t
    have a := (hf i).2.1
    have b := (hf i).2.2
    rw [t,posts,mem_insert,mem_singleton] at a b
    exact (show ∀ i j : Cell, row i = row j → col i = col j → i = j by decide) i j
      (ui (a.resolve_right (uv _ _))) (vi (b.resolve_left (uv _ _).symm))
  refine ⟨⟨f,inj,(eq_of_subset_of_card_le (image_subset_iff.mpr (fun i _ => (hf i).1))
    (by rw [card_image_of_injective _ inj,h.valid.size]; decide)).symm,?_,?_⟩,⟨u,v,ui,vi,hu,hv,posts⟩,?_⟩
  · intro i
    rw [main,beq_iff_eq]
    constructor
    · intro k
      have t := (h.valid.square p _ (hu (row i)) _ (hv (col i))).unique
        (hf i) (show (e (row i)).val ∈ B.grid p ∧ u (row i) ∈ B.posts (e (row i)).val ∧ v (col i) ∈ B.posts (e (row i)).val from
          ⟨d.sub (inc _),by rw [eq]; simp,by rw [eq,k]; simp⟩)
      rw [t]
      exact (mem_filter.mp (inc _)).2
    intro k
    obtain ⟨j,t⟩ := e.surjective ⟨f i,mem_filter.mpr ⟨(hf i).1,k⟩⟩
    have r : (e j).val = f i := congrArg Subtype.val t
    have a := (hf i).2.1
    have b := (hf i).2.2
    rw [← r,eq,mem_insert,mem_singleton] at a b
    exact (ui (a.resolve_right (uv _ _))).trans (vi (b.resolve_left (uv _ _).symm)).symm
  · intro i j
    simp only [far,Bool.and_eq_true,bne_iff_ne,posts,disjoint_insert_left,
    disjoint_singleton_left,mem_insert,mem_singleton,ui.eq_iff,vi.eq_iff]
    have a := uv (row i) (col j)
    have b := uv (row j) (col i)
    grind
  intro i
  have a := (show ∀ k, row (atDiagonal k) = k ∧ col (atDiagonal k) = k by decide) i
  exact (h.valid.square p _ (hu (row (atDiagonal i))) _ (hv (col (atDiagonal i)))).unique
    (hf _) ⟨d.sub (inc _),by rw [eq,a.1]; simp,by rw [eq,a.2]; simp⟩

theorem Sieved.view (h : B.Sieved) (hx : x ∈ B.Z) (z : B.deficit p x = 0) :
    Nonempty (B.View p x) := by
  have d := h.diagonal hx z
  let e := (Finset.equivFinOfCardEq d.size).symm
  obtain ⟨V,_⟩ := h.arranged hx z e
  exact ⟨V⟩

def Together (B : Board P L) (p : Fin 3) (x y : P) :=
  ∃ l ∈ B.grid p, x ∈ B.ends l ∧ y ∈ B.ends l

omit [DecidableEq P] [DecidableEq L] in
theorem Together.swap (h : B.Together p x y) : B.Together p y x := by
  obtain ⟨l,t,a,b⟩ := h
  exact ⟨l,t,b,a⟩

omit [DecidableEq L] in
theorem Together.unique (h : B.Valid) (n : x ≠ y) {q} (a : B.Together p x y)
    (b : B.Together q x y) : p = q := by
  obtain ⟨l,hl,u,v⟩ := a
  obtain ⟨m,hm,s,t⟩ := b
  obtain ⟨_,j,k⟩ := h.edge _ _ hl
  have eq := (h.complete _ (j u) _ (j v) n (k _ u _ v n)).unique
    ⟨⟨p,hl⟩,u,v⟩ ⟨⟨q,hm⟩,s,t⟩
  exact h.index _ _ _ hl (eq.symm ▸ hm)

namespace View
variable (V : B.View p x) {a b : Edge} {z : P}

omit [DecidableEq P] in
theorem mem (i) : V.cell i ∈ B.grid p := by rw [V.grid]; exact mem_image_of_mem _ (mem_univ i)

def Shows (V : B.View p x) (y : P) (a : Edge) :=
  ∀ i, onPair a i = true ↔ y ∈ B.ends (V.cell i)

theorem pair (h : B.Sieved) (hy : y ∈ B.Z) (neX : x ≠ y) (k : B.deficit p y = 1) :
    ∃ a ∈ places, V.Shows y a := by
  have n : (B.incident y p).card = 2 := by
    have t := h.degree_eq p y hy
    change (B.incident y p).card + B.deficit p y = 3 at t
    omega
  obtain ⟨l,m,ne,eq⟩ := card_eq_two.mp n
  have t (s) (hs : s ∈ ({l,m} : Finset L)) := mem_filter.mp
    (show s ∈ B.incident y p by rw [eq]; exact hs)
  obtain ⟨hl,u⟩ := t l (by simp)
  obtain ⟨hm,v⟩ := t m (by simp)
  obtain ⟨i,_,rfl⟩ := mem_image.mp (V.grid ▸ hl : l ∈ univ.image V.cell)
  obtain ⟨j,_,rfl⟩ := mem_image.mp (V.grid ▸ hm : m ∈ univ.image V.cell)
  have farij := (V.post _ _).mpr (h.valid.post_disjoint hl hm ne u v)
  have diff : i ≠ j := fun e => ne (congrArg _ e)
  have nn : ¬ (main i ∧ main j) := by
    intro w
    have e := h.valid.contact hl hm ne.symm
    have lo : 1 < (B.ends (V.cell j) ∩ B.ends (V.cell i)).card := one_lt_card.mpr
      ⟨x,mem_inter.mpr ⟨(V.diag _).mp w.2,(V.diag _).mp w.1⟩,y,mem_inter.mpr ⟨v,u⟩,
        neX⟩
    omega
  have seen (s) : y ∈ B.ends (V.cell s) ↔ i = s ∨ j = s := by
    have r : y ∈ B.ends (V.cell s) ↔ V.cell s ∈ B.incident y p :=
      ⟨fun r => mem_filter.mpr ⟨V.mem _,r⟩,fun r => (mem_filter.mp r).2⟩
    rw [r,eq,mem_insert,mem_singleton,V.inj.eq_iff,V.inj.eq_iff,eq_comm (a := s) (b := i),
      eq_comm (a := s) (b := j)]
  rcases lt_or_gt_of_ne diff with e|e
  · exact ⟨(i,j),places_mem _ _ e farij nn,fun s => by simp [onPair,seen]⟩
  exact ⟨(j,i),places_mem _ _ e ((V.post _ _).mpr ((V.post _ _).mp farij).symm)
    (fun t => nn t.symm),fun s => by simp [onPair,seen,or_comm]⟩

end View
end TomarPencil.Board
