import MathProofs.DyadicRank.SquareJobs

/-! The rank-48 tensor on one mutable word array, with an immutable
coefficient bank. Mixes and output dots read the current array. A
recursive call receives addresses of its operands, never a suspended
computation of either operand. -/
noncomputable section
namespace DyadicRank.Shared.Ram
open SevenProduct SevenWords Matrix BufferStack
open Rank48 (Tables Ix splitIndex mix dot)

def mixView (B p m : ℕ) (row : Ix → ℕ) (A : View (4^(m+1))) : View (4^m) :=
  fun a => mix B p row ((A a).submatrix (splitIndex m) (splitIndex m))

theorem mix_below {z m : ℕ} (B p : ℕ) (row : Ix → ℕ) {A : View (4^(m+1))}
    (ha : Below z A) : Below z (mixView B p m row A) := by
  intro a b h e
  unfold mixView
  rw [ha e]

/-- Read one lane from each of the 48 slots, with no intermediate
array of post-combinations. -/
def post (B p m : ℕ) (T : Bank) (Z : Fin 48 → Sq ℕ (4^m)) : Sq ℕ (4^(m+1)) :=
  let e := (splitIndex m).symm
  of fun i j => dot B p (entry fun r => T.P r ((e i).1,(e j).1))
    (entry fun r => Z r (e i).2 (e j).2) (List.range 48)

theorem post_eq (B p m : ℕ) (T : Tables) (A C : View (4^(m+1))) (a : Mem) :
    post B p m (bank T) (fun r => Rank48.run B p T m
      (mixView B p m ((bank T).L r) A a) (mixView B p m ((bank T).R r) C a)) =
      Rank48.run B p T (m+1) (A a) (C a) := by
  let e := splitIndex m
  have h := finish_eq B p T (Rank48.run B p T m) ((A a).submatrix e e) ((C a).submatrix e e)
  simp only [finish,hold_eq] at h
  rw [Rank48.run]
  exact congrArg (fun U : Rank48.Grid ℕ (4^m) => U.submatrix e.symm e.symm) h

def gatherFee (B t m : ℕ) := 2*16*(4^m)^2*(price B + 6*t)
def postFee (B t m : ℕ) := 16*48*(4^m)^2*(price B + 6*t)

theorem square_step (B t m : ℕ) :
    48*(squareCost B t m + gatherFee B t m) + postFee B t m = squareCost B t (m+1) := by
  unfold squareCost gatherFee postFee
  conv_rhs => rw [Rank48.budget,MomentGrid.moves]
  ring

def node (B p t m : ℕ) (T : Bank) (K : Job (4^m)) : Job (4^(m+1)) :=
  fun A C out z a =>
    let X := fun r => mixView B p m (T.L r) A
    let Y := fun r => mixView B p m (T.R r) C
    let u := loop K (gatherFee B t m) z X Y a 48
    let W := fun b => post B p m T (fun r => load (4^m) (slot (4^m) z r.val) b)
    (store out W u.1,u.2+postFee B t m)

theorem tensor_top (m z : ℕ) :
    z + peak (tensorPlan (m+1)) = slot (4^m) z (48+2) + peak (tensorPlan m) := by
  have he : peak (BufferStack.copies (tensorPlan m) 48) = peak (tensorPlan m) :=
    le_antisymm (peak_copies _ _) (le_max_left _ (peak (BufferStack.copies (tensorPlan m) 47)))
  rw [tensorPlan,peak,he,slot,add_assoc]

set_option maxHeartbeats 800000 in
theorem node_spec {B p t m : ℕ} {T : Tables} {K : Job (4^m)}
    (hk : Correct K (Rank48.run B p T m) (peak (tensorPlan m)) (squareCost B t m)) :
    Correct (node B p t m (bank T) K) (Rank48.run B p T (m+1))
      (peak (tensorPlan (m+1))) (squareCost B t (m+1)) := by
  intro A C out z a ha hc ho hs
  let X := fun r => mixView B p m ((bank T).L r) A
  let Y := fun r => mixView B p m ((bank T).R r) C
  let u := loop K (gatherFee B t m) z X Y a 48
  let W : View (4^(m+1)) :=
    fun b => post B p m (bank T) (fun r => load (4^m) (slot (4^m) z r.val) b)
  rw [tensor_top] at hs
  obtain ⟨e,r,tally⟩ := loop_spec hk (gatherFee B t m) z X Y a
    (fun _ => mix_below _ _ _ ha) (fun _ => mix_below _ _ _ hc) hs 48 le_rfl
  have hu : out+(4^(m+1))^2 ≤ u.1.size := by
    have he : u.1.size = a.size := e.size
    have := slot_ge (4^m) z (48+2)
    omega
  have hw : ∀ b, Change out (out+(4^(m+1))^2) u.1 b →
      W b = Rank48.run B p T (m+1) (A a) (C a) := by
    intro b eb
    refine Eq.trans ?_ (post_eq B p m T A C a)
    apply congrArg (post B p m (bank T))
    funext i
    exact (load_eq eb (Or.inr (ho.trans (slot_ge (4^m) z i.val)))).trans (r i i.isLt)
  obtain ⟨ew,rw'⟩ := store_spec W _ hu hw
  rw [tensor_top]
  exact ⟨⟨⟨u.1,e,ew⟩,rw'⟩,(congrArg (· + postFee B t m) tally).trans (square_step B t m)⟩

def tensor (B p t : ℕ) (T : Bank) : (m : ℕ) → Job (4^m)
  | 0 => fun A C out _ a =>
    let v := (Bits.times B p (A a 0 0) B (C a 0 0)).1
    (store out (fun _ => of fun (_ _ : Fin 1) => v) a,Bits.productCost B + 3*t)
  | m+1 => node B p t m T (tensor B p t T m)

theorem tensor_spec (B p t : ℕ) (T : Tables) (m : ℕ) :
    Correct (tensor B p t (bank T) m) (Rank48.run B p T m)
      (peak (tensorPlan m)) (squareCost B t m) := by
  induction m with
  | zero =>
    intro A C out z a _ _ ho hs
    let M := Rank48.run B p T 0 (A a) (C a)
    obtain ⟨e,r⟩ := store_spec (a := a) (z := out) (fun _ => M) M
      (ho.trans ((Nat.le_add_right _ _).trans hs)) (fun _ _ => rfl)
    exact ⟨⟨⟨a,Change.refl _ _ _,e⟩,r⟩,rfl⟩
  | succ m ih => exact node_spec ih

/-- The same returned value and charge as the array-of-pairs schedule. -/
theorem tensor_read (B p t : ℕ) (T : Tables) (m : ℕ) (A C : View (4^m))
    (out z : ℕ) (a : Mem) (ha : Below z A) (hc : Below z C) (ho : out+(4^m)^2 ≤ z)
    (hs : z + peak (tensorPlan m) ≤ a.size) :
    let u := tensor B p t (bank T) m A C out z a
    (load (4^m) out u.1,u.2) = multiply B p t (bank T) m (A a) (C a) := by
  obtain ⟨e,tally⟩ := tensor_spec B p t T m A C out z a ha hc ho hs
  rw [multiply_eq]
  exact Prod.ext e.2 tally

end DyadicRank.Shared.Ram
