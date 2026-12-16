import MathProofs.TomarPencil.Codes
import MathProofs.TomarPencil.Encoding

/-! Every sieved board occurs in the 188-pattern census. -/
namespace TomarPencil
open Finset
variable {P L : Type*} [DecidableEq P] [DecidableEq L]

namespace Board
variable {B : Board P L} {U V W : Finset P}

/-- Relate a sorted triple of additive codes to the actual three zero groups. -/
def Matches (B : Board P L) (t : ℕ × ℕ × ℕ) : Prop :=
  ∃ U V W, B.parts = {U,V,W} ∧ (B.code U,B.code V,B.code W) = t

omit [DecidableEq L] in
theorem Valid.union_eq (h : B.Valid) (e : B.parts = {U,V,W}) : B.Z = U ∪ V ∪ W := by
  ext z
  constructor
  · intro hz
    obtain ⟨T,⟨ht,k⟩,_⟩ := h.split _ hz
    rw [e,mem_insert,mem_insert,mem_singleton] at ht
    rw [mem_union,mem_union]
    rcases ht with rfl | rfl | rfl <;> tauto
  rw [mem_union,mem_union]
  rintro ((a | a) | a)
  · exact (h.part U (by simp [e])).2 a
  · exact (h.part V (by simp [e])).2 a
  exact (h.part W (by simp [e])).2 a

omit [DecidableEq L] in
theorem Valid.disj (h : B.Valid) (hu : U ∈ B.parts) (hv : V ∈ B.parts) (n : U ≠ V) :
    Disjoint U V :=
  disjoint_left.mpr fun _ a b => n (h.apart_parts hu hv a b)

namespace Sieved

theorem budget (h : B.Sieved) (hu : U ∈ B.parts) (hv : V ∈ B.parts) (hw : W ∈ B.parts)
    (a : U ≠ V) (b : U ≠ W) (c : V ≠ W) (p) :
    B.tally U p = 0 ∨ B.tally V p + B.tally W p ≤ 1 := by
  by_cases n : B.tally U p = 0
  · exact Or.inl n
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (U.filter fun x => B.deficit p x = 2).card from
    Nat.pos_of_ne_zero n)
  obtain ⟨hx,t⟩ := mem_filter.mp hx
  have lim := h.high_outside hu hx (p := p) (mem_filter.mpr ⟨(h.valid.part _ hu).2 hx,t⟩)
  have sub (T) (ht : T ∈ B.parts) (ne : U ≠ T) :
      T.filter (fun z => B.deficit p z = 2) ⊆ B.high p \ U := by
    intro z hz
    obtain ⟨hz,k⟩ := mem_filter.mp hz
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨(h.valid.part _ ht).2 hz,k⟩,
      fun u => ne (h.valid.apart_parts hu ht u hz)⟩
  have v := le_trans (card_le_card (union_subset (sub V hv a) (sub W hw b))) lim
  rw [card_union_of_disjoint (Disjoint.mono (filter_subset _ _) (filter_subset _ _)
    (h.valid.disj hv hw c))] at v
  exact Or.inr v

theorem classified (h : B.Sieved) (a : U ≠ V) (b : U ≠ W) (c : V ≠ W)
    (e : B.parts = {U,V,W}) (s : B.code U ≤ B.code V) (t : B.code V ≤ B.code W) :
    (B.code U,B.code V,B.code W) ∈ Patterns.candidates := by
  have hu : U ∈ B.parts := by simp [e]
  have hv : V ∈ B.parts := by simp [e]
  have hw : W ∈ B.parts := by simp [e]
  have r := h.residue
  have u : B.code B.Z = B.code U + B.code V + B.code W := by
    unfold code
    rw [h.valid.union_eq e,sum_union (disjoint_union_left.mpr
      ⟨h.valid.disj hu hw b,h.valid.disj hv hw c⟩),sum_union (h.valid.disj hu hv a)]
  rw [u] at r
  apply Patterns.mem (h.code_mem hu) (h.code_mem hv) (h.code_mem hw) s t
  have lim (p : Fin 3) (k : ℕ) (i : B.code U / k % 16 = B.tally U p)
      (j : B.code V / k % 16 = B.tally V p) (l : B.code W / k % 16 = B.tally W p) :
      Patterns.limited k (B.code U) (B.code V) (B.code W) = true := by
    simp only [Patterns.limited,i,j,l,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq]
    exact ⟨⟨h.budget hu hv hw a b c _,h.budget hv hu hw a.symm c b _⟩,
      h.budget hw hu hv b.symm c.symm a _⟩
  simp only [Patterns.passes,Bool.and_eq_true,beq_iff_eq]
  exact ⟨⟨⟨r,lim 0 _ (h.digits hu).1 (h.digits hv).1 (h.digits hw).1⟩,
    lim 1 _ (h.digits hu).2.1 (h.digits hv).2.1 (h.digits hw).2.1⟩,
    lim 2 _ (h.digits hu).2.2 (h.digits hv).2.2 (h.digits hw).2.2⟩

theorem pattern (h : B.Sieved) : ∃ t ∈ Patterns.candidates, B.Matches t := by
  have make (X Y Z : Finset P) (a : X ≠ Y) (b : X ≠ Z) (c : Y ≠ Z)
      (e : B.parts = {X,Y,Z}) (s : B.code X ≤ B.code Y) (t : B.code Y ≤ B.code Z) :
      ∃ t ∈ Patterns.candidates, B.Matches t :=
    ⟨_,h.classified a b c e s t,X,Y,Z,e,rfl⟩
  obtain ⟨X,Y,Z,a,b,c,e⟩ := card_eq_three.mp h.valid.three
  have perm (T : Finset (Finset P)) (k : ∀ t, t ∈ T ↔ t = X ∨ t = Y ∨ t = Z) : B.parts = T :=
    by ext t; rw [e,mem_insert,mem_insert,mem_singleton,k]
  rcases le_total (B.code X) (B.code Y) with xy | yx
  · rcases le_total (B.code Y) (B.code Z) with yz | zy
    · exact make X Y Z a b c e xy yz
    rcases le_total (B.code X) (B.code Z) with xz | zx
    · exact make X Z Y b a c.symm (perm _ (by intro t; simp only [mem_insert,mem_singleton]; tauto)) xz zy
    exact make Z X Y b.symm c.symm a (perm _ (by intro t; simp only [mem_insert,mem_singleton]; tauto)) zx xy
  rcases le_total (B.code X) (B.code Z) with xz | zx
  · exact make Y X Z a.symm c b (perm _ (by intro t; simp only [mem_insert,mem_singleton]; tauto)) yx xz
  rcases le_total (B.code Y) (B.code Z) with yz | zy
  · exact make Y Z X c a.symm b.symm (perm _ (by intro t; simp only [mem_insert,mem_singleton]; tauto)) yz zx
  exact make Z Y X c.symm b.symm a.symm (perm _ (by intro t; simp only [mem_insert,mem_singleton]; tauto)) zy yx

end Sieved
end Board

/-- The remaining enumeration can be split into 188 independent cases. -/
def CoversPattern (P L : Type*) [DecidableEq P] [DecidableEq L] (tables : List Entry)
    (t : ℕ × ℕ × ℕ) : Prop :=
  ∀ B : Board P L, B.Sieved → B.Matches t → ∃ e ∈ tables, ∃ key dirs, B.Encodes key e.choices dirs

theorem enumerated_of_cases {tables : List Entry}
    (h : ∀ t ∈ Patterns.candidates, CoversPattern P L tables t) : Enumerated P L tables := by
  intro B hb
  obtain ⟨t,ht,k⟩ := hb.pattern
  exact h t ht B hb k

end TomarPencil
