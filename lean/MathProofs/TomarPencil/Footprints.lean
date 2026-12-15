import MathProofs.TomarPencil.Layouts

/-! Number all multiple endpoints of a given packet simultaneously.
Uniqueness of a line through two zeros prohibits repeated pairs of cells,
including a pair contained in a diagonal. -/
namespace TomarPencil.Board
open Finset Tiles
variable {P L : Type*} [DecidableEq P] [DecidableEq L]
  {B : Board P L} {p : Fin 3} {x y : P}

def middle (B : Board P L) (p) := B.Z.filter fun u => B.deficit p u = 1
def multiple (B : Board P L) (p) := B.low p ∪ B.middle p

theorem Sieved.middle_card (h : B.Sieved) (p) :
    (B.middle p).card = 9 - 2 * (B.low p).card := by
  have s := card_filter_add_card_filter_not (s := B.Z) (fun u => B.deficit p u = 0)
  have t := card_filter_add_card_filter_not (s := B.Z.filter fun u => ¬ B.deficit p u = 0)
    (fun u => B.deficit p u = 1)
  have a : ((B.Z.filter fun u => ¬ B.deficit p u = 0).filter fun u => B.deficit p u = 1) =
      B.middle p := by
    ext u
    simp only [middle,mem_filter]
    grind
  have b : ((B.Z.filter fun u => ¬ B.deficit p u = 0).filter fun u => ¬ B.deficit p u = 1) =
      B.high p := by
    ext u
    simp only [high,mem_filter]
    by_cases hu : u ∈ B.Z
    · have k := h.bound p hu
      grind
    simp [hu]
  rw [a,b,← h.equal_extremes] at t
  rw [h.valid.zeros] at s
  change (B.low p).card + _ = 9 at s
  omega

namespace View
variable (V : B.View p x)

def Prints (y : P) (a : ℕ) : Prop :=
  ∀ i : Cell, a.testBit i.val = true ↔ y ∈ B.ends (V.cell i)

theorem triad (h : B.Sieved) (hy : y ∈ B.low p) :
    ∃ a ∈ (273 :: triads), V.Prints y a := by
  obtain ⟨u,v⟩ := mem_filter.mp hy
  have t := h.diagonal u v
  obtain ⟨l,m,n,d,e,f,g⟩ := card_eq_three.mp t.size
  have a : l ∈ B.incident y p := by simp [g]
  have b : m ∈ B.incident y p := by simp [g]
  have c : n ∈ B.incident y p := by simp [g]
  obtain ⟨i,_,rfl⟩ := mem_image.mp (V.grid ▸ t.sub a : l ∈ univ.image V.cell)
  obtain ⟨j,_,rfl⟩ := mem_image.mp (V.grid ▸ t.sub b : m ∈ univ.image V.cell)
  obtain ⟨k,_,rfl⟩ := mem_image.mp (V.grid ▸ t.sub c : n ∈ univ.image V.cell)
  refine ⟨_,triad_mem i j k ((V.post _ _).mpr (t.unique _ a _ b d))
    ((V.post _ _).mpr (t.unique _ a _ c e)) ((V.post _ _).mpr (t.unique _ b _ c f)),?_⟩
  intro s
  have q : y ∈ B.ends (V.cell s) ↔ V.cell s ∈ B.incident y p :=
    ⟨fun r => mem_filter.mpr ⟨V.mem _,r⟩,fun r => (mem_filter.mp r).2⟩
  simp only [q,g,mem_insert,mem_singleton,V.inj.eq_iff,Nat.testBit_or,Bool.or_eq_true,
    Nat.testBit_two_pow,decide_eq_true_eq,Fin.val_inj]
  tauto

theorem domino (h : B.Sieved) (hx : x ∈ B.low p) (hy : y ∈ B.middle p) :
    ∃ a ∈ dominoes, V.Prints y a := by
  have ne : x ≠ y := by
    rintro rfl
    exact Nat.zero_ne_one ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2)
  obtain ⟨a,r,k⟩ := V.pair h (mem_filter.mp hy).1 ne (mem_filter.mp hy).2
  refine ⟨_,List.mem_map.mpr ⟨a,r,rfl⟩,?_⟩
  intro s
  rw [← k s]
  simp only [onPair,Nat.testBit_two_pow,Nat.testBit_or,Bool.or_eq_true,decide_eq_true_eq,
    beq_iff_eq,Fin.val_inj]

theorem number (h : B.Sieved) (hx : x ∈ B.low p) : ∃ f : P → ℕ, f x = 273 ∧
    (∀ u ∈ B.low p, f u ∈ (273 :: triads)) ∧ (∀ u ∈ B.middle p, f u ∈ dominoes) ∧
    ∀ u ∈ B.multiple p, V.Prints u (f u) := by
  have t (u : P) : ∃ a : ℕ, (u = x → a = 273) ∧ (u ∈ B.low p → a ∈ (273 :: triads)) ∧
      (u ∈ B.middle p → a ∈ dominoes) ∧ (u ∈ B.multiple p → V.Prints u a) := by
    have diff (r : u ∈ B.low p) (s : u ∈ B.middle p) : False :=
      Nat.zero_ne_one ((mem_filter.mp r).2.symm.trans (mem_filter.mp s).2)
    by_cases e : u = x
    · subst u
      exact ⟨273,fun _ => rfl,fun _ => List.mem_cons_self ..,fun v => (diff hx v).elim,
        fun _ i => by rw [main_bits,V.diag]⟩
    by_cases r : u ∈ B.low p
    · obtain ⟨a,k,j⟩ := V.triad h r
      exact ⟨a,fun v => (e v).elim,fun _ => k,fun v => (diff r v).elim,fun _ => j⟩
    by_cases s : u ∈ B.middle p
    · obtain ⟨a,k,j⟩ := V.domino h hx s
      exact ⟨a,fun v => (e v).elim,fun v => (r v).elim,fun _ => k,fun _ => j⟩
    exact ⟨0,fun v => (e v).elim,fun v => (r v).elim,fun v => (s v).elim,
      fun v => ((mem_union.mp v).elim r s).elim⟩
  choose f hf using t
  exact ⟨f,(hf x).1 rfl,fun u => (hf u).2.1,fun u => (hf u).2.2.1,fun u => (hf u).2.2.2⟩

theorem unique (h : B.Sieved) {u v a b} (hu : u ∈ B.multiple p)
    (k : V.Prints u a) (j : V.Prints v b) (sub : a &&& b = a) : u = v := by
  have t : 1 < (B.incident u p).card := by
    have z : u ∈ B.Z ∧ B.deficit p u ≤ 1 := by
      rcases mem_union.mp hu with r|r <;> obtain ⟨w,e⟩ := mem_filter.mp r <;>
        exact ⟨w,by omega⟩
    have s := h.degree_eq p _ z.1
    change (B.incident u p).card + _ = 3 at s
    omega
  have same (l) (hl : l ∈ B.incident u p) : v ∈ B.ends l := by
    obtain ⟨hl,w⟩ := mem_filter.mp hl
    obtain ⟨i,_,rfl⟩ := mem_image.mp (V.grid ▸ hl : l ∈ univ.image V.cell)
    have z := congrArg (fun n : ℕ => n.testBit i.val) sub
    rw [← j i]
    change (a &&& b).testBit i.val = a.testBit i.val at z
    rw [Nat.testBit_and,(k _).mpr w,Bool.true_and] at z
    exact z
  obtain ⟨l,r,m,s,n⟩ := one_lt_card.mp t
  have c := h.valid.contact (mem_filter.mp s).1 (mem_filter.mp r).1 n
  exact card_le_one.mp (show (B.ends l ∩ B.ends m).card ≤ 1 by omega)
    _ (mem_inter.mpr ⟨(mem_filter.mp r).2,(mem_filter.mp s).2⟩)
    _ (mem_inter.mpr ⟨same l r,same m s⟩)

end View
end TomarPencil.Board
