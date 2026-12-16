import MathProofs.ATSPCore.TapeBudget
import MathProofs.ATSPCore.FullRecovery

/-! The search ignores the supplied core and exceptional entries. Its
only inputs are the serialized tables and the two binary parameter lists. -/
namespace ATSPCore.Tape
open Circuit Meter
variable {V I J : Type} {b n k m : ℕ}

noncomputable section
open Finset
open scoped Classical

def recoverInput [Fintype V] [Fintype I] (v : Emit.Order V) (a : Emit.Order I) (s : Shelf V I b)
    (l depth budget : List Bool) :=
  (collect v a b l).seq (readCap (Fintype.card V) (Fintype.card I) b) fun x =>
    compute v s (fun i => x (.inl i)) depth budget

theorem recovery :
    ∃ e : ℕ, ∀ (V I : Type) [Fintype V] [Fintype I] [Nonempty V] (b : ℕ),
    let n := Fintype.card V
    let w := Fintype.card I
    ∃ s : Shelf V I b, s.Generated (Emit.Order.all V) (Emit.Order.all I) ∧
    ∀ (v : Emit.Order V) (a : Emit.Order I) (d : Table V I)
      (depth budget : List Bool) (sz : (writeTable v a d).length = b),
      let j := Table.job d (input_size v a d sz.le).2.2
      let L := number depth
      let m := number budget
      let t := cap V L
      let g := obstructionGates n w b t
      let x := (findCore v s (fields j) depth budget).value
      let z := optimizeAfter j L x
      let u := resumeBill j L x
      let r := recoverInput v a s (writeTable v a d) depth budget
      let c := readCap n w b
      SearchAnswer j L m x ∧
      (if ∃ S, Fits (j.N.Admits j.w L) univ m S then Answer j.w z else z = none) ∧
      Models r z (c+(decodeTime n depth.length budget.length + time n g t (min m n) + (1+u.1)))
        (c+recoveryPeak j L m x) ∧
      r.peak + resident n w b ≤ ((writeTable v a d).length+2)^e := by
  obtain ⟨u,full⟩ := full_recovery
  obtain ⟨q,poly⟩ := polynomial
  have pow (i : ℕ) : Poly (fun j : ℕ => j) (fun j => (j+2)^i) := ⟨i,fun _ => le_rfl⟩
  obtain ⟨e,both⟩ := (pow q).add (pow u)
  refine ⟨e,?_⟩
  intro V I fV fI ne b
  obtain ⟨s,gen,h⟩ := full V I b
  refine ⟨s,gen,fun v a d depth budget sz => ?_⟩
  obtain ⟨hn,ha,small⟩ := input_size v a d sz.le
  obtain ⟨ans,ok,cost,space⟩ := h v (Table.job d small) depth budget
  obtain ⟨val,t,p⟩ := collect_ok v a d small sz.le
  have cap : readCap (Fintype.card V) (Fintype.card I) b ≤ (b+2)^q := by
    have := poly _ _ _ 0 0 _ hn ha le_rfl (Nat.zero_le _) (Nat.zero_le _)
    unfold capacity setupCost at this
    omega
  simp only [recoverInput,Run.seq,val,source,Emit.feed,Sum.elim_inl]
  refine ⟨ans,ok,⟨cost.value,cost.safe,Nat.add_le_add t cost.work,
    max_le (p.trans (Nat.le_add_right ..)) (Nat.add_le_add_left cost.liveBits _)⟩,?_⟩
  rw [sz]
  apply le_trans _ (both b)
  rw [max_eq_right (p.trans (Nat.le_add_right ..)),Nat.add_assoc]
  exact Nat.add_le_add cap (space b hn ha le_rfl)

end

end ATSPCore.Tape
