import MathProofs.CubicGraceful.Refine
import MathProofs.CubicGraceful.Decode
import MathProofs.CubicGraceful.Check

/-! A certificate for a representative includes the isomorphism to
the mixed-radix decoder. Disconnected representatives only need a cut. -/
namespace CubicGraceful.Refine
open SimpleGraph Function

variable {n : ℕ} [NeZero n] {t : ℕ}

def tree (n t : ℕ) [NeZero n] : Bool :=
  (List.finRange n).all fun x => x == 0 || (row t x).any fun y => decide (y < x)

theorem connected (ht : check n t) (h : tree n t) : (graph n t).Connected := by
  have reach (x : Fin n) : (graph n t).Reachable x 0 := by
    induction x using WellFoundedLT.induction with
    | ind x ih =>
      have hx := List.all_eq_true.mp h x (List.mem_finRange x)
      simp only [Bool.or_eq_true,beq_iff_eq,List.any_eq_true,decide_eq_true_eq] at hx
      rcases hx with rfl | ⟨y,hy,lt⟩
      · exact .refl _
      exact ((valid ht x).2 y |>.mp hy).reachable.trans (ih y lt)
  exact ⟨fun x y => (reach x).trans (reach y).symm⟩

def separated (n t k : ℕ) [NeZero n] : Bool :=
  decide (0 < k ∧ k < n) && (List.finRange n).all fun x =>
    (row t x).all fun y => decide (x.val < k → y.val < k)

theorem disconnected {k : ℕ} (h : separated n t k) : ¬ (graph n t).Connected := by
  simp only [separated,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_finRange,
    true_implies] at h
  have along {x y : Fin n} (w : (graph n t).Walk x y) (hx : x.val < k) : y.val < k := by
    induction w with
    | nil => exact hx
    | cons e _ ih => exact ih (h.2 _ _ e.2.1 hx)
  intro conn
  obtain ⟨w⟩ := conn (0 : Fin n) ⟨k,h.1.2⟩
  exact (lt_irrefl k) (along w h.1.1)

def digit (a i : ℕ) := a / 2^(5*i) % 32

/-- Read the two vertices assigned to each difference from a packed
list and compare their labels with the corresponding decoder digits. -/
def readback (n t c L pairs : ℕ) [NeZero n] : Bool :=
  let f := fun x : Fin n => digit L x.val
  unique ((List.finRange n).map f) &&
    (List.finRange (3*n/2)).all fun i =>
      let x := vertex n (digit pairs (2*i.val))
      let y := vertex n (digit pairs (2*i.val+1))
      containsAt n t x.val y.val && (f x == lower c i && f y == upper c i)

theorem iso_of_readback {c L pairs : ℕ} (ht : check n t) (h : readback n t c L pairs) :
    Nonempty (graph n t ≃g decode (3*n/2) c) := by
  classical
  let m := 3*n/2
  let f := fun x : Fin n => digit L x.val
  let a := fun i : Fin m => vertex n (digit pairs (2*i.val))
  let b := fun i : Fin m => vertex n (digit pairs (2*i.val+1))
  simp only [readback,Bool.and_eq_true,unique_iff,containsAt_iff,beq_iff_eq,List.all_eq_true,List.mem_finRange,
    true_implies] at h
  have inj : Injective f := fun x y =>
    (List.nodup_map_iff_inj_on (List.nodup_finRange n)).mp h.1 x (List.mem_finRange x)
      y (List.mem_finRange y)
  have spec (i : Fin m) :
      (graph n t).Adj (a i) (b i) ∧ f (a i) = lower c i ∧ f (b i) = upper c i :=
    ⟨((valid ht _).2 _).mp (h.2 i).1,(h.2 i).2⟩
  let edges : Fin m → (graph n t).edgeSet := fun i =>
    ⟨s(a i,b i),(graph n t).mem_edgeSet.mpr (spec i).1⟩
  have gaps (i : Fin m) : gap f (edges i).val = i.val+1 := by
    change gap f s(a i,b i) = _
    rw [gap_mk,(spec i).2.1,(spec i).2.2,max_eq_right (endpoint_bounds c i).1.le,
      min_eq_left (endpoint_bounds c i).1.le,upper,Nat.add_sub_cancel_left]
  have unique : Injective edges := by
    intro i j he
    have e := gaps i
    rw [he,gaps] at e
    exact Fin.ext (Nat.add_right_cancel e.symm)
  have onto := ((Fintype.bijective_iff_injective_and_card edges).mpr
    ⟨unique,by
      rw [Fintype.card_fin,← Nat.card_eq_fintype_card]
      have := degree_count (cubic ht)
      unfold m
      omega⟩).2
  have occurs (x y : Fin n) (adj : (graph n t).Adj x y) :
      ∃ i, (x = a i ∧ y = b i) ∨ (x = b i ∧ y = a i) := by
    obtain ⟨i,he⟩ := onto ⟨s(x,y),(graph n t).mem_edgeSet.mpr adj⟩
    exact ⟨i,Sym2.eq_iff.mp (congrArg Subtype.val he.symm)⟩
  have used (x : Fin n) : ∃ i : Fin m, f x = lower c i ∨ f x = upper c i := by
    have adj := ((valid ht x).2 (vertex n (t / 2^(15*x.val) % 32))).mp (by simp [row])
    obtain ⟨i,⟨e,_⟩ | ⟨e,_⟩⟩ := occurs x _ adj
    · exact ⟨i,.inl (e ▸ (spec i).2.1)⟩
    · exact ⟨i,.inr (e ▸ (spec i).2.2)⟩
  let g : Fin n → Endpoint m c := fun x => ⟨f x,used x⟩
  have ga (i : Fin m) : g (a i) = left c i := Subtype.ext (spec i).2.1
  have gb (i : Fin m) : g (b i) = right c i := Subtype.ext (spec i).2.2
  have gi : Injective g := fun _ _ he => inj (congrArg Subtype.val he)
  have gs : Surjective g := by
    rintro ⟨z,i,hz | hz⟩
    · exact ⟨a i,Subtype.ext ((spec i).2.1.trans hz.symm)⟩
    · exact ⟨b i,Subtype.ext ((spec i).2.2.trans hz.symm)⟩
  refine ⟨⟨Equiv.ofBijective g ⟨gi,gs⟩,?_⟩⟩
  intro x y
  change (decode m c).Adj (g x) (g y) ↔ (graph n t).Adj x y
  constructor
  · rintro ⟨i,hi⟩
    rw [← ga,← gb] at hi
    rcases Sym2.eq_iff.mp hi with ⟨hx,hy⟩ | ⟨hx,hy⟩
    · rw [gi hx,gi hy]; exact (spec i).1
    · rw [gi hx,gi hy]; exact (spec i).1.symm
  · intro adj
    obtain ⟨i,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ := occurs x y adj
    · exact ⟨i,by rw [ga,gb]⟩
    · exact ⟨i,by rw [ga,gb,Sym2.eq_swap]⟩

end CubicGraceful.Refine
