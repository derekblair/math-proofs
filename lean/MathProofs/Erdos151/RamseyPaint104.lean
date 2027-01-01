import MathProofs.Erdos151.RamseyColor102

/-! A certificate for the original spoke test using a partial colouring.
At depth k+1, supply k classes with no disjoint pair in a class.
For each uncovered value x supply a certificate at depth k for the
subsequence disjoint from x. The search for the colouring is external. -/
open Finset
namespace Erdos151.ActiveCuts.RowMasks.Paint104

def clean : List ℕ → Bool
  | [] => true
  | x :: xs => xs.all (fun y => x &&& y != 0) && clean xs

theorem meet {xs : List ℕ} (ok : clean xs = true) {x y : ℕ}
    (i : x ∈ xs) (j : y ∈ xs) (apart : x &&& y = 0) : x = y := by
  induction xs with
  | nil => exact (List.not_mem_nil i).elim
  | cons a xs ih =>
    rw [clean,Bool.and_eq_true_iff] at ok
    rcases List.mem_cons.mp i with rfl|hi <;> rcases List.mem_cons.mp j with rfl|hj
    · rfl
    · have ne := List.all_eq_true.mp ok.1 y hj
      simp [apart] at ne
    · have ne := List.all_eq_true.mp ok.1 x hi
      have rev : y &&& x = 0 := (Nat.land_comm y x).trans apart
      simp [rev] at ne
    · exact ih ok.2 hi hj

inductive Tree where
  | node (colours : List ℕ) (branches : List (ℕ × Tree))

def group (ps : List (ℕ × ℕ)) (c : ℕ) : List ℕ :=
  (ps.filter fun p => p.2 == c).map Prod.fst

def check : ℕ → List ℕ → Tree → Bool
  | 0, _, _ => false
  | k+1, xs, .node colours bs =>
    let ps := xs.zip colours
    (ps.map Prod.fst == xs) &&
      ps.all (fun p => decide (p.2 < k) || bs.any (fun b => b.1 == p.1)) &&
      (List.range k).all (fun c => clean (group ps c)) &&
      bs.all (fun b => check k (xs.filter fun y => b.1 &&& y == 0) b.2)

theorem sound {k : ℕ} {xs : List ℕ} {tree : Tree} (ok : check k xs tree = true)
    (D : Finset ℕ) (mem : ∀ v ∈ D, v ∈ xs) (size : D.card = k)
    (apart : ∀ v ∈ D, ∀ w ∈ D, v ≠ w → v &&& w = 0) : False := by
  induction k generalizing xs tree D with
  | zero => simp [check] at ok
  | succ k ih =>
    cases tree with
    | node cs bs =>
      simp only [check,Bool.and_eq_true_iff] at ok
      obtain ⟨⟨⟨data,valid⟩,classes⟩,branches⟩ := ok
      have out (b : ℕ × Tree) (j : b ∈ bs) : b.1 ∉ D := by
        intro i
        apply ih (List.all_eq_true.mp branches b j) (D.erase b.1)
        · intro v a
          obtain ⟨ne,h⟩ := mem_erase.mp a
          exact List.mem_filter.mpr ⟨mem v h,beq_iff_eq.mpr (apart _ i _ h ne.symm)⟩
        · rw [card_erase_of_mem i,size,Nat.add_sub_cancel]
        · intro v a w c
          exact apart v (mem_erase.mp a).2 w (mem_erase.mp c).2
      have seen : ∀ v ∈ D, ∃ c, c < k ∧ v ∈ group (xs.zip cs) c := by
        intro v i
        have z : v ∈ (xs.zip cs).map Prod.fst := by rw [eq_of_beq data]; exact mem v i
        obtain ⟨⟨w,c⟩,j,e⟩ := List.mem_map.mp z
        change w = v at e
        subst w
        rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp valid _ j) with h|h
        · exact ⟨c,of_decide_eq_true h,List.mem_map.mpr
            ⟨(v,c),List.mem_filter.mpr ⟨j,by simp⟩,rfl⟩⟩
        obtain ⟨b,l,r⟩ := List.any_eq_true.mp h
        have eq : b.1 = v := eq_of_beq r
        exact (out b l (eq.symm ▸ i)).elim
      choose! f hf using seen
      have inj : Set.InjOn f ↑D := by
        intro v i w j eq
        by_contra ne
        have test := List.all_eq_true.mp classes (f v) (List.mem_range.mpr (hf v i).1)
        have wmem := (hf w j).2
        rw [← eq] at wmem
        exact ne (meet test (hf v i).2 wmem (apart _ i _ j ne))
      have sub : D.image f ⊆ range k := by
        intro c i
        obtain ⟨v,j,rfl⟩ := mem_image.mp i
        exact mem_range.mpr (hf v j).1
      have bound := card_le_card sub
      rw [card_image_of_injOn inj,card_range,size] at bound
      omega

theorem spoke {s d : ℕ} {g xs : List ℕ} {t : Tree}
    (sig : spokeSignatures s g = xs) (nz : xs.all (fun x => x != 0) = true)
    (ok : check d xs t = true) : spokeCheck s d g = true := by
  simp only [spokeCheck,sig,nz,Color102.excludes_of_noPack d xs nz (sound ok),Bool.and_true]

end Erdos151.ActiveCuts.RowMasks.Paint104
