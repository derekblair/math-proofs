import HasseGapBoard
import HasseInterpolation

/-! The two endpoints determine every allowed gap of an outside
vertex. We reserve one additional type per core label. Unused
and empty intervals cause no change to the counting argument. -/
namespace HasseCounting
open CoMoMRecursiveEvaluator CoMoMRecursiveGeneric HasseFixedCoreCount

def types (h : ℕ) := h + (h+1)*(h+1)
abbrev Index (h : ℕ) := Fin h ⊕ (Fin (h+1) × Fin (h+1))

noncomputable def alphabet (h : ℕ) : Index h ≃ Alphabet (types h) :=
  Fintype.equivOfCardEq (by
    apply Eq.trans _ (cardAlphabet (types h)).symm
    simp [Index,types])

variable {V : Type} [DecidableEq V] [PartialOrder V] [DecidableLT V]

def lower (c : List V) (x : V) := (c.toFinset.filter (· < x)).sup (coreRank c)
def back (c : List V) (x : V) :=
  (c.toFinset.filter (x < ·)).sup (fun y => c.length - c.idxOf y)

theorem lower_le (c : List V) (x : V) (j : ℕ) :
    lower c x ≤ j ↔ ∀ y ∈ c, y < x → coreRank c y ≤ j := by
  simp only [lower,Finset.sup_le_iff,Finset.mem_filter,List.mem_toFinset,and_imp]

theorem back_le (c : List V) (x : V) {j : ℕ} (hj : j ≤ c.length) :
    back c x ≤ c.length-j ↔ ∀ y ∈ c, x < y → j < coreRank c y := by
  simp only [back,Finset.sup_le_iff,Finset.mem_filter,List.mem_toFinset,and_imp,coreRank]
  exact forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ => by omega

def index (c : List V) (x : V) : Index c.length :=
  if h : x ∈ c then .inl ⟨c.idxOf x,List.idxOf_lt_length_iff.mpr h⟩
  else .inr (⟨lower c x,Nat.lt_succ_of_le ((lower_le c x _).mpr fun _ hy _ =>
      List.idxOf_lt_length_iff.mpr hy)⟩,
    ⟨back c x,Nat.lt_succ_of_le (Finset.sup_le fun _ _ => Nat.sub_le ..)⟩)

def accepts (c : List V) (i : Slot c) : Index c.length → Bool
  | .inl t => decide (i.val = 2*(t.val+1))
  | .inr (a,b) => decide (i.val % 2 = 1 ∧ a.val ≤ i.val/2 ∧ b.val ≤ c.length-i.val/2)

theorem accepts_iff (c : List V) (i : Slot c) (x : V) :
    accepts c i (index c x) = true ↔ fits c i x := by
  by_cases h : x ∈ c
  · simp [index,accepts,h,fits,coreRank]
  simp only [index,dite_eq_right h,accepts,decide_eq_true_eq,fits,ite_eq_right h]
  constructor
  · rintro ⟨odd,a,b⟩
    have hi := i.isLt
    unfold bound at hi
    have j : i.val/2 ≤ c.length := by omega
    exact ⟨_,j,by omega,(lower_le c x _).mp a,(back_le c x j).mp b⟩
  · rintro ⟨j,hj,e,a,b⟩
    rw [e,show (2*j+1)/2 = j by omega]
    exact ⟨by omega,(lower_le c x j).mpr a,(back_le c x hj).mpr b⟩

noncomputable def typeOf (c : List V) (x : V) := alphabet c.length (index c x)

noncomputable def allows (c : List V) (i : Slot c) (t : Alphabet (types c.length)) :=
  accepts c i ((alphabet c.length).symm t)

variable [Fintype V]

noncomputable def fixedSolve (c : List V) : ℚ := labeledSolve (typeOf c) (allows c)

theorem fixed_solve (c : List V) (cn : c.Nodup)
    (cover : ∀ ⦃a b : V⦄, a ⋖ b → a ∈ c ∨ b ∈ c)
    (core : c.Pairwise (fun a b => ¬ b < a)) :
    fixedSolve c = Nat.card (FixedExt c) := by
  have e : (fun i x => allows c i (typeOf c x) = true) = fits c := by
    funext i x
    simp [allows,typeOf,accepts_iff]
  rw [fixedSolve,labeled_solve,e,Nat.card_congr (fixedCoreListEquiv c cn cover core),
    Nat.card_congr (gapEquiv c)]

end HasseCounting
