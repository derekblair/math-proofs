import MathProofs.PrescribedCDC.Register

/-!
# Stem symmetry of the entire register

The two colours other than the normalized stem may be exchanged. We check
this on the supplied data as well as proving how to use it. Each natural
number comparison reads a column of up to 256 different profiles.
-/

namespace MarkedTreeCut.FivePalette
open Finset

abbrev twist := map4 swapMap

theorem twice (p : Point) : twist (twist p) = p := funext fun i => t2 (p i)

def Row.Stable (a : Row) : Prop := ∀ p ∈ a.points, twist p ∈ a.points

theorem twist_rename (e : Rename) (p : Point) : twist (rename e p) = rename e (twist p) := by
  have h : recover (twist p) = fun i => swapMap (recover p i) := by
    apply projection_inj_on_stem (recover_total _)
    · rw [← map_sum,recover_total]
      decide
    · rw [project_recover]
      change twist p = twist (projection (recover p))
      rw [project_recover]
  change twist (rename e p) = projection (recover (twist p) ∘ e.symm)
  rw [h]
  rfl

theorem Row.Stable.act {a : Row} (h : a.Stable) (e : Rename) : (a.act e).Stable := by
  intro p hp
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
  rw [twist_rename]
  exact mem_image_of_mem _ (h _ hx)

theorem twist_fork (p q : Point) : forkOne (twist q,twist p) = forkTwo (p,q) := by
  have h : ∀ a b : Color, Lmap (swapMap b) + Rmap (swapMap a) =
      swapMap (Lmap a + Rmap b) := by decide
  exact funext fun i => h (p i) (q i)

theorem reverse_subset {a b : Row} (ha : a.Stable) (hb : b.Stable) :
    (a.join b).points ⊆ (b.join a).points := by
  intro p hp
  have mem (x y : Point) (h : (x,y) ∈ a.points ×ˢ b.points) :
      (twist y,twist x) ∈ b.points ×ˢ a.points :=
    mem_product.mpr ⟨hb _ (mem_product.mp h).2,ha _ (mem_product.mp h).1⟩
  rcases mem_union.mp hp with hl|hr
  · obtain ⟨⟨x,y⟩,h,rfl⟩ := mem_image.mp hl
    have e : forkTwo (twist y,twist x) = forkOne (x,y) := by
      change twist (forkOne _) = _
      rw [twist_fork]
      exact twice _
    exact mem_union_right _ (mem_image.mpr ⟨_,mem x y h,e⟩)
  · obtain ⟨⟨x,y⟩,h,rfl⟩ := mem_image.mp hr
    exact mem_union_left _ (mem_image.mpr ⟨_,mem x y h,twist_fork x y⟩)

theorem join_comm_stable {a b : Row} (ha : a.Stable) (hb : b.Stable) :
    a.join b = b.join a := by
  have eq : joinPoints a.points b.points = joinPoints b.points a.points :=
    Subset.antisymm (reverse_subset ha hb) (reverse_subset hb ha)
  have ec : joinCap a.cap b.cap = joinCap b.cap a.cap := by
    funext s
    unfold joinCap
    rw [Nat.add_comm (a.cap s), Nat.add_comm (a.cap (opp s))]
  unfold Row.join
  rw [eq,ec]

namespace Register

/-- The lowest bit of each 352-bit field, including unused rows. -/
def stripe : ℕ → ℕ
  | 0 => 0
  | k+1 => (stripe k <<< 352) ||| 1

def column (b i : ℕ) := (b >>> i) &&& stripe 256
def mate (i : ℕ) : ℕ := i ^^^ (i >>> 4)
def stable (b : ℕ) : Bool :=
  (List.range 256).all fun i => i ≥ mate i || column b i == column b (mate i)

set_option maxRecDepth 4096 in
theorem checkIndex : ∀ p : Point, index p < 256 ∧
    index (twist p) = mate (index p) := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
theorem all_blocks : data.all stable = true := by decide +kernel

theorem stripe_bit {j k : ℕ} (h : j < k) : (stripe k).testBit (352*j) = true := by
  induction k generalizing j with
  | zero => omega
  | succ k ih =>
    rw [stripe,Nat.testBit_or]
    cases j with
    | zero => simp
    | succ j =>
      rw [Nat.testBit_shiftLeft,decide_eq_true (by omega : 352*(j+1) ≥ 352),
        show 352*(j+1)-352=352*j by omega,ih (by omega)]
      rfl

theorem column_at (n i j : ℕ) (hj : j < 256) :
    (column n i).testBit (352*j) = (n >>> (352*j)).testBit i := by
  rw [column,Nat.testBit_and,stripe_bit hj,Nat.testBit_shiftRight,Nat.testBit_shiftRight,
    Nat.add_comm i,Bool.and_true]

theorem column_eq {n : ℕ} (h : stable n = true) (p : Point) :
    column n (index p) = column n (index (twist p)) := by
  have pair (q : Point) (lt : index q < index (twist q)) :
      column n (index q) = column n (index (twist q)) := by
    have u := List.all_eq_true.mp h _ (List.mem_range.mpr (checkIndex q).1)
    rw [← (checkIndex q).2] at u
    simpa [Nat.not_le.mpr lt] using u
  rcases lt_trichotomy (index p) (index (twist p)) with lt|eq|gt
  · exact pair _ lt
  · rw [eq]
  · simpa only [twice] using (pair (twist p) (by rwa [twice])).symm

theorem mem_block {k n : ℕ} {a : Row} (ha : a ∈ block k n) :
    ∃ j < k, a = unpack (n >>> (352*j)) := by
  induction k generalizing n with
  | zero => simp [block] at ha
  | succ k ih =>
    rw [block] at ha
    split at ha
    · contradiction
    rcases List.mem_cons.mp ha with rfl|h
    · exact ⟨0,by omega,by simp⟩
    obtain ⟨j,hj,rfl⟩ := ih h
    exact ⟨j+1,by omega,by rw [← Nat.shiftRight_add,show 352+352*j=352*(j+1) by omega]⟩

theorem rows_stable (a : Row) (ha : a ∈ rows) : a.Stable := by
  rcases List.mem_cons.mp ha with rfl|h
  · intro p hp
    obtain rfl := mem_singleton.mp hp
    exact mem_singleton.mpr (by decide +kernel)
  obtain ⟨n,hn,ha⟩ := List.mem_flatMap.mp h
  obtain ⟨j,hj,rfl⟩ := mem_block ha
  intro p hp
  have hc := column_eq (List.all_eq_true.mp all_blocks n hn) p
  have eq := congrArg (fun w : ℕ => w.testBit (352*j)) hc
  rw [column_at _ _ _ hj,column_at _ _ _ hj] at eq
  exact mem_filter.mpr ⟨mem_univ _,eq.symm.trans (mem_filter.mp hp).2⟩

end Register
end MarkedTreeCut.FivePalette
