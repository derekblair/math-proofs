import MathProofs.TomarPencil.Tape

/-! Local fidelity of individual rows suffices to transport the checked
mask lists to the abstract search. Extra numerical rows are harmless. -/
namespace TomarPencil.ExactCover.Tape
open Finset
variable {α : Type*} [DecidableEq α] {pool : Finset (Finset α)} {mask : Finset α → ℕ}
  {D : Tape} {out : List ℕ} {f : ℕ → α}

theorem removed {x y k : ℕ} : (removeBits x y).testBit k = true ↔
    x.testBit k = true ∧ y.testBit k = false := by
  rw [removeBits,Nat.testBit_xor,Nat.testBit_and]
  cases x.testBit k <;> cases y.testBit k <;> decide

theorem branch {next : ℕ → ℕ → ℕ → ℕ → Bool} {live left acc n pending stream j : ℕ}
    (h : D.branches next live left acc n pending stream = true)
    (b : pending.testBit (4*j) = true) :
    ∃ pos, next (removeBits live (D.objects j D.column))
      (removeBits left (D.objects j (fun k => 2^k))) (acc ||| D.pairs j) pos = true := by
  induction n generalizing pending stream with
  | zero =>
    rw [branches,beq_iff_eq] at h
    simp [h] at b
  | succ n ih =>
    rw [branches,Bool.and_eq_true] at h
    by_cases e : stream % 256 = j
    · subst j
      exact ⟨_,h.1⟩
    apply ih h.2
    exact removed.mpr ⟨b,by rw [Nat.testBit_two_pow,decide_eq_false_iff_not]; omega⟩

/-- A local check on a single row. No partitions, pivot choices or
list memberships occur in this condition. -/
structure Row (D : Tape) (f : ℕ → α) (mask : Finset α → ℕ) (A : Finset α) (j : ℕ) : Prop where
  pair : D.pairs j = mask A
  codes : ∀ p, (D.objects j (fun k => 2^k)).testBit p = true ↔ p < 54 ∧ f p ∈ A
  column : ∀ p < 54, (D.column p).testBit (4*j) = true ↔ f p ∈ A

def Ready (D : Tape) (f : ℕ → α) (mask : Finset α → ℕ) (pool : Finset (Finset α))
    (S : Finset α) (live : ℕ) : Prop :=
  ∀ A ∈ pool, A ⊆ S → ∃ j, D.Row f mask A j ∧ live.testBit (4*j) = true

omit [DecidableEq α] in
/-- The selected row only removes rows sharing an object with it. -/
theorem Row.conflict {A B : Finset α} {j i : ℕ} (a : D.Row f mask A j)
    (b : D.Row f mask B i) (t : (D.objects j D.column).testBit (4*i) = true) :
    ∃ x ∈ A, x ∈ B := by
  have one (p) (h : (D.column p).testBit (4*i) = true)
      (k : (D.objects j (fun n => 2^n)).testBit p = true) : ∃ x ∈ A, x ∈ B := by
    obtain ⟨u,v⟩ := (a.codes _).mp k
    exact ⟨_,v,(b.column _ u).mp h⟩
  simp only [objects,Nat.testBit_or,Bool.or_eq_true] at t
  rcases t with ((((t|t)|t)|t)|t)|t
  all_goals exact one _ t (by simp [objects,Nat.testBit_two_pow])

theorem sound {live left acc pos n v : ℕ} {S : Finset α}
    (h : D.visit out n live left acc pos = true) (r : D.Ready f mask pool S live)
    (s : ∀ p < 54, left.testBit p = true ↔ f p ∈ S)
    (t : Pick pool mask n S v) : acc ||| v ∈ out := by
  induction n generalizing S live left acc pos v with
  | zero =>
    cases t
    rw [visit,List.contains_iff_mem] at h
    simpa using h
  | succ n ih =>
    let stream := D.code >>> (12*pos)
    let p := stream % 64
    rw [visit,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
    have hp : p < 54 := h.1.1
    have bit : left.testBit p = true := by
      have eq : (left >>> p) % 2 = 1 := h.1.2
      simpa only [Nat.testBit_shiftRight,Nat.add_zero] using
        (Nat.mod_two_eq_one_iff_testBit_zero.mp eq)
    obtain ⟨A,a,b,k,m,t',rfl⟩ := t.front ((s p hp).mp bit)
    obtain ⟨j,l,w⟩ := r A a b
    have ok : (live &&& D.column p).testBit (4*j) = true := by
      rw [Nat.testBit_and,Bool.and_eq_true]
      exact ⟨w,(l.column p hp).mpr k⟩
    obtain ⟨q,next⟩ := branch h.2 ok
    rw [← Nat.or_assoc,← l.pair]
    refine ih next ?_ ?_ t'
    · intro B y z
      obtain ⟨i,d,e⟩ := r B y (fun _ u => (mem_sdiff.mp (z u)).1)
      refine ⟨i,d,removed.mpr ⟨e,?_⟩⟩
      apply Bool.eq_false_iff.mpr
      intro u
      obtain ⟨x,xa,xb⟩ := l.conflict d u
      exact (mem_sdiff.mp (z xb)).2 xa
    intro x hx
    rw [removed,s x hx,Bool.eq_false_iff,ne_eq,l.codes,mem_sdiff,and_iff_right hx]

theorem inclusion {S : Finset α} (h : D.check out = true)
    (rows : D.Ready f mask pool S D.flags) (e : ∀ p < 54, f p ∈ S)
    (pivot : Pivot α) : ∀ v ∈ solve pool mask pivot 9 S, v ∈ out := by
  intro v hv
  have eq : ∀ p < 54, (2^54-1 : ℕ).testBit p = true ↔ f p ∈ S := by
    intro p hp
    rw [Nat.testBit_two_pow_sub_one,decide_eq_true_eq]; exact iff_of_true hp (e p hp)
  simpa using sound h rows eq (pick pivot hv)

end TomarPencil.ExactCover.Tape
