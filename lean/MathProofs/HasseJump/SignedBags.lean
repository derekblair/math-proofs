import MathProofs.HasseJump.Steps
import MathProofs.URMTreewidth.Counting

/-! # Local signs for counting required bump sets

A pin is a distinct visible rank, even if several vertices share it.
These identities concern the rank choices for fixed discrete data. They
do not enumerate selections or assert an invariant for a counting table.
-/
namespace HasseJump.SignedBags
open Finset URMTreewidth

variable {V : Type*} [DecidableEq V]

/-- Use addition for parity, so no truncated subtraction enters the algebra. -/
def sign (levels pins : ℕ) : ℤ := (-1)^(levels + pins)

theorem sign_eq {levels pins : ℕ} (h : pins ≤ levels) :
    sign levels pins = (-1 : ℤ)^(levels - pins) :=
  (neg_one_pow_sub h).symm

/-- Count classes using the stored code, without reconstructing a labeling. -/
theorem classes (bag : List V) (lam : V → ℕ) (nd : bag.Nodup) :
    (codeL bag lam).toFinset.card = (bag.toFinset.image lam).card := by
  have count (x : V) : (bag.filter fun y => lam y ≤ lam x).length =
      lvl bag.toFinset lam (lam x) := by
    rw [← List.toFinset_card_of_nodup (nd.filter _),List.toFinset_filter]
    simp only [lvl,decide_eq_true_eq]
  have eq : (codeL bag lam).toFinset = (bag.toFinset.image lam).image (lvl bag.toFinset lam) := by
    rw [image_image]
    ext z
    simp only [codeL,List.mem_toFinset,List.mem_map,mem_image,Function.comp_apply,count]
  rw [eq]
  apply card_image_of_injOn
  intro x hx y hy e
  rcases lt_trichotomy x y with h|h|h
  · exact absurd e (lvl_lt_of_lt _ _ h (mem_image.mp hy)).ne
  · exact h
  · exact absurd e (lvl_lt_of_lt _ _ h (mem_image.mp hx)).ne'

private theorem append_image (bag : List V) (x : V) (lam : V → ℕ) :
    (bag ++ [x]).toFinset.image lam = insert (lam x) (bag.toFinset.image lam) := by
  have e : (bag ++ [x]).toFinset = insert x bag.toFinset := by
    ext z
    simp
  rw [e,image_insert]

def forgetFactor (s : HasseJump.State) : ℤ :=
  if s.g.toFinset.card = (forget s).g.toFinset.card then 1 else -1

theorem forget_factor [Fintype V] (bag : List V) (x : V) (S : V → V → Bool) (lam : V → ℕ)
    (nd : (bag ++ [x]).Nodup) :
    forgetFactor (stateOf S (bag ++ [x]) lam) =
      if lam x ∈ bag.toFinset.image lam then 1 else -1 := by
  have h : bag.Nodup := (List.nodup_append.mp nd).1
  unfold forgetFactor
  rw [forget_stateOf bag x S lam nd]
  simp only [stateOf,classes _ lam nd,classes _ lam h,append_image]
  by_cases seen : lam x ∈ bag.toFinset.image lam
  · rw [insert_eq_of_mem seen,ite_eq_left rfl,ite_eq_left seen]
  · rw [card_insert_of_notMem seen,ite_eq_right (Nat.succ_ne_self _),ite_eq_right seen]

/-- Hiding a vertex costs one minus sign exactly when its class disappears. -/
theorem forget_sign [Fintype V] (bag : List V) (x : V) (S : V → V → Bool) (lam : V → ℕ)
    (nd : (bag ++ [x]).Nodup) (levels : ℕ) :
    let s := stateOf S (bag ++ [x]) lam
    sign levels (forget s).g.toFinset.card =
      forgetFactor s * sign levels s.g.toFinset.card := by
  dsimp only
  rw [forget_stateOf bag x S lam nd,forget_factor bag x S lam nd]
  have h : bag.Nodup := (List.nodup_append.mp nd).1
  simp only [stateOf,classes _ lam nd,classes _ lam h,append_image]
  by_cases seen : lam x ∈ bag.toFinset.image lam
  · rw [insert_eq_of_mem seen,ite_eq_left seen,one_mul]
  · rw [card_insert_of_notMem seen,ite_eq_right seen]
    simp only [sign,← Nat.add_assoc,pow_succ]
    ring

variable {A B : Finset V}

/-- Outside the sheet the value is irrelevant. On its vertices the ranks are dense. -/
def rank (a : WeakOrder A) (x : V) : ℕ :=
  if h : x ∈ A then (a.level ⟨x,h⟩).val else 0

theorem agree_of_codes (a : WeakOrder A) (b : WeakOrder B) (bag : List V)
    (nd : bag.Nodup) (sep : bag.toFinset = A ∩ B)
    (eq : codeL bag (rank a) = codeL bag (rank b)) : WeakOrder.Agree a b := by
  intro x y
  have mem (z : ↥(A ∩ B)) : z.val ∈ bag := by
    rw [← List.mem_toFinset,sep]
    exact z.property
  have ha := (codeL_mono bag (rank a) nd (mem x) (mem y)).1
  have hb := (codeL_mono bag (rank b) nd (mem x) (mem y)).1
  rw [eq] at ha
  have h := ha.symm.trans hb
  simp only [rank,dite_eq_left (mem_inter.mp x.property).1,dite_eq_left (mem_inter.mp y.property).1,
    dite_eq_left (mem_inter.mp x.property).2,dite_eq_left (mem_inter.mp y.property).2] at h
  exact h

theorem shared_classes (a : WeakOrder A) (bag : List V) (nd : bag.Nodup)
    (sep : bag.toFinset = A ∩ B) :
    sharedAnchorCount (B := B) a = (codeL bag (rank a)).toFinset.card := by
  let f := fun x : ↥(A ∩ B) => a.level ⟨x.val,(mem_inter.mp x.property).1⟩
  change (univ.image f).card = _
  rw [← card_image_of_injective (univ.image f) Fin.val_injective,image_image,
    classes _ _ nd,sep]
  refine congrArg Finset.card ?_
  ext z
  constructor
  · intro hz
    obtain ⟨x,_,rfl⟩ := mem_image.mp hz
    exact mem_image.mpr ⟨x.val,x.property,by
      simp only [rank,dite_eq_left (mem_inter.mp x.property).1,Function.comp_apply,f]⟩
  · intro hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact mem_image.mpr ⟨⟨x,hx⟩,mem_univ _,by
      simp only [rank,dite_eq_left (mem_inter.mp hx).1,Function.comp_apply,f]⟩

/-- With the common bag visible this is multiplication of the two hidden
signs. With the entire second order visible it is insertion of extra pins. -/
theorem glue (a : WeakOrder A) (b : WeakOrder B) (bag : List V)
    (nd : bag.Nodup) (sep : bag.toFinset = A ∩ B)
    (eq : codeL bag (rank a) = codeL bag (rank b)) (pins : ℕ) :
    (∑ w : WeakOrder ↥(A ∪ B), if IsGluing a b w then sign w.numLevels.val pins else 0) =
      sign a.numLevels.val (codeL bag (rank a)).toFinset.card * sign b.numLevels.val pins := by
  have hc : sharedAnchorCount (B := B) a ≤ a.numLevels.val := by
    unfold sharedAnchorCount
    apply le_trans (card_le_univ _)
    rw [Fintype.card_fin]
  rw [← shared_classes a bag nd sep]
  calc
    _ = (∑ w : WeakOrder ↥(A ∪ B),
          if IsGluing a b w then (-1 : ℤ)^w.numLevels.val else 0) * (-1)^pins := by
      rw [sum_mul]
      refine sum_congr rfl fun w _ => ?_
      by_cases h : IsGluing a b w <;> simp [h,sign,pow_add]
    _ = _ := by
      rw [signedGlue_weakOrder a b (agree_of_codes a b bag nd sep eq),
        neg_one_pow_sub (by omega)]
      simp only [sign,pow_add]
      ring

theorem insert_pins (a : WeakOrder A) (b : WeakOrder B) (bag : List V)
    (nd : bag.Nodup) (sep : bag.toFinset = A ∩ B)
    (eq : codeL bag (rank a) = codeL bag (rank b)) :
    (∑ w : WeakOrder ↥(A ∪ B),
      if IsGluing a b w then sign w.numLevels.val b.numLevels.val else 0) =
      sign a.numLevels.val (codeL bag (rank a)).toFinset.card := by
  rw [glue a b bag nd sep eq,sign_eq (le_refl b.numLevels.val),Nat.sub_self,pow_zero,mul_one]

end HasseJump.SignedBags
