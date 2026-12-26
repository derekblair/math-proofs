import HasseInitialBank

namespace HasseCounting.Stack.SampleSweep
open Reg Arith Routines Odometer CoMoMRecursiveEvaluator CoMoMContraction CoMoMActualStep
set_option maxRecDepth 4096
set_option maxHeartbeats 2400000
local notation:max v "[" k " ↦ " t "]" => Function.update v k t

variable {M r w : ℕ} {s : Store Reg} {m : Fin M → ℕ} {p : Alphabet r → ℤ}
  {D : Fin M → Alphabet r → ℚ}

/-- Free registers for each call. The histories, counters and both record
banks may have arbitrary tails. Reserve one full degree per remaining level. -/
structure BankFrame (w : ℕ) (m : Fin M → ℕ) (p : Alphabet r → ℤ) (s : Store Reg) : Prop where
  call : CallReady s w p
  sweep : SweepReady M r s
  clean : offsetState s (w+1) List.nil List.nil List.nil = s
  slots : s (work 4) = ulist (List.ofFn m)
  six : s (work 6) = []
  seven : s (work 7) = []
  eight : s (work 8) = []
  nine : s (work 9) = []
  margin : ∀ i, -2^w + (r:ℤ)*M ≤ p i ∧ p i < 2^w

theorem BankFrame.range (h : BankFrame w m p s) (i) : -2^w ≤ p i ∧ p i < 2^w := by
  have := h.margin i
  have : 0 ≤ (r:ℤ)*M := by positivity
  omega

theorem BankFrame.normalize (h : BankFrame w m p s) :
    slotState (s[work 21 ↦ s (work 21)]) M (List.ofFn m) (s (work 5)) 0 = s := by
  unfold slotState
  rw [Function.update_eq_self,← h.slots,Function.update_eq_self,Function.update_eq_self,
    ← h.six,Function.update_eq_self,show unary 0 = List.nil from rfl,← h.seven,
    Function.update_eq_self,h.six,← h.eight,Function.update_eq_self,h.eight,← h.nine,
    Function.update_eq_self,← h.sweep.bound,Function.update_eq_self]

private theorem cleanTransfer {v : Store Reg} (h : BankFrame w m p s)
    (same : ∀ x, (∀ i, x = work i → i = 1 ∨ i = 2) → v x = s x) :
    offsetState v (w+1) List.nil List.nil List.nil = v := by
  funext x
  have e := congrFun h.clean x
  cases x with
  | work i =>
    by_cases hi : i = 1 ∨ i = 2
    · rw [same _ (by simpa using hi)]
      rcases hi with rfl|rfl <;> exact e
    · simp only [offsetState]
      split_ifs <;> first | rfl | tauto
  | _ => first | rfl | rw [same _ (by simp)]; exact e

theorem BankFrame.fill (h : BankFrame w m p s) (D : Fin M → Alphabet r → ℚ) (j : ℕ) :
    BankFrame w m p (filled s m D p w j) := by
  refine ⟨⟨h.call.target,h.call.count,h.call.width,h.call.temp,h.call.scratch,h.call.left,
    h.call.out,h.call.saved,h.call.result⟩,⟨h.sweep.empty,h.sweep.bound,h.sweep.count,?_⟩,
    cleanTransfer h ?_,h.slots,h.six,h.seven,h.eight,h.nine,h.margin⟩
  · intro i lo hi
    have ne : i ≠ 25 := by omega
    simp [filled,ne,h.sweep.scratch i lo hi]
  · intro x hx
    have ne : x ≠ work 25 := fun e => (by decide : ¬ ((25:Fin 512) = 1 ∨ (25:Fin 512) = 2)) (hx _ e)
    exact Function.update_of_ne ne _ _

variable {P : Alphabet (r+1) → ℤ}

def subTarget (P : Alphabet (r+1) → ℤ) := fun i : Alphabet r => P (.inl i)

theorem BankFrame.descend (h : BankFrame w m P s) :
    BankFrame w m (subTarget P) (down s w P) := by
  refine ⟨h.call.downReady,⟨h.sweep.empty,h.sweep.bound,rfl,?_⟩,
    cleanTransfer h ?_,h.slots,h.six,h.seven,h.eight,h.nine,?_⟩
  · intro i lo hi
    have a : i ≠ 0 := by omega
    have b : i ≠ 11 := by omega
    have c : i ≠ 20 := by omega
    have d : i ≠ 22 := by omega
    simp [down,suspended,a,b,c,d,h.sweep.scratch i lo hi]
  · intro x hx
    cases x with
    | work i => rcases hx i rfl with rfl|rfl <;> rfl
    | _ => rfl
  · intro i
    have e := h.margin (.inl i)
    unfold subTarget
    push_cast at e
    rw [add_mul,one_mul] at e
    omega

private theorem scratchTransfer {v : Store Reg} (h : BankFrame w m p s)
    (same : ∀ i : Fin 512, 12 ≤ i.val → i.val ≤ 17 → v (work i) = s (work i)) :
    ∀ i : Fin 512, 12 ≤ i.val → i.val ≤ 17 → v (work i) = [] :=
  fun i lo hi => (same i lo hi).trans (h.sweep.scratch i lo hi)

private theorem scratchCases (i : Fin 512) (lo : 12 ≤ i.val) (hi : i.val ≤ 17) :
    i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 := by omega

theorem BankFrame.scalar (h : BankFrame w m p s) (w' : ℕ) (y : ℤ) :
    BankFrame w m p (marked (tagged s false)) ∧ BankFrame w m p (stored s false w' y) := by
  constructor <;>
    refine ⟨⟨h.call.target,h.call.count,h.call.width,h.call.temp,h.call.scratch,h.call.left,
      h.call.out,h.call.saved,h.call.result⟩,⟨h.sweep.empty,h.sweep.bound,h.sweep.count,
      scratchTransfer h ?_⟩,cleanTransfer h ?_,h.slots,h.six,h.seven,h.eight,h.nine,h.margin⟩
  all_goals
    first
    | intro i lo hi; rcases scratchCases i lo hi with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
    | intro x hx
      cases x with
      | work i => rcases hx i rfl with rfl|rfl <;> rfl
      | _ => rfl

noncomputable def shiftedP (M : ℕ) (p : Alphabet r → ℤ) (j : ℕ) : Alphabet r → ℤ :=
  CoMoMActualLoop.inactiveTarget p (roundOffset M r j)

theorem BankFrame.block (h : BankFrame w m p s)
    (reserve : ∀ i, -2^w + ((r:ℤ)+1)*M ≤ p i) (D : Fin M → Alphabet r → ℚ)
    (j : ℕ) (ok : deg (roundOffset M r j) ≤ M) :
    BankFrame w m (shiftedP M p j) (blockFrame s m D p w j) := by
  refine ⟨⟨rfl,h.call.count,h.call.width,h.call.temp,h.call.scratch,h.call.left,
    h.call.out,h.call.saved,h.call.result⟩,⟨h.sweep.empty,h.sweep.bound,h.sweep.count,
    scratchTransfer h ?_⟩,cleanTransfer h ?_,h.slots,h.six,h.seven,h.eight,h.nine,?_⟩
  · intro i lo hi
    rcases scratchCases i lo hi with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  · intro x hx
    cases x with
    | work i => rcases hx i rfl with rfl|rfl <;> rfl
    | _ => rfl
  · intro i
    have low := reserve i
    rw [add_mul,one_mul] at low
    have high := (h.range i).2
    have bound : roundOffset M r j i ≤ M :=
      (Finset.single_le_sum (f := roundOffset M r j) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)).trans ok
    change -2^w + (r:ℤ)*M ≤ p i - (roundOffset M r j i : ℤ) ∧
      p i - (roundOffset M r j i : ℤ) < 2^w
    omega

noncomputable def cellFrame (s : Store Reg) (m : Fin M → ℕ) (D : Fin M → Alphabet r → ℚ)
    (p : Alphabet r → ℤ) (w : ℕ) (k : Fin M) :=
  marked (tagged (calledSlot (collected s m D p w (k.val+1)) m (s (work 5)) (s (work 21)) k) true)

theorem BankFrame.cell (h : BankFrame w m p s) (D : Fin M → Alphabet r → ℚ) (k : Fin M) :
    BankFrame w (VertexCoverMoments.bump m k) p (cellFrame s m D p w k) := by
  refine ⟨⟨h.call.target,h.call.count,h.call.width,h.call.temp,h.call.scratch,h.call.left,
    h.call.out,h.call.saved,h.call.result⟩,⟨h.sweep.empty,rfl,h.sweep.count,
    scratchTransfer h ?_⟩,cleanTransfer h ?_,rfl,rfl,rfl,rfl,rfl,h.margin⟩
  · intro i lo hi
    rcases scratchCases i lo hi with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  · intro x hx
    cases x with
    | work i => rcases hx i rfl with rfl|rfl <;> rfl
    | _ => rfl

end HasseCounting.Stack.SampleSweep
