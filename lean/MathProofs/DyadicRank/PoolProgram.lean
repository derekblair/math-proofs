import MathProofs.DyadicRank.PoolDemand

/-! Exact contracts for sequential calls with potentially different
result types. The demand and postcondition are specification data.
The program itself just passes on the returned memory. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Pool
variable {n : ℕ} {α β : Type}

abbrev Program (n : ℕ) (α : Type) := Store n → Option α × Store n

def Outcome (a : Store n) (d : Need) (P : α → Prop) : Option α → Prop
  | none => ¬ Fits a d
  | some x => Fits a d ∧ P x

def Spec (f : Program n α) (d : Need) (P : α → Prop) : Prop :=
  ∀ a, Valid a → Restored a (f a).2 ∧ Outcome a d P (f a).1

def idle (n : ℕ) : Program n Unit := fun a => (some (),a)

theorem idle_spec (n : ℕ) : Spec (idle n) ⟨0,0⟩ (fun _ => True) := by
  intro a ha
  exact ⟨⟨rfl,rfl,rfl,fun _ _ => rfl,fun _ _ => rfl⟩,⟨ha.left,ha.right⟩,trivial⟩

def sequence (f : Program n α) (g : Program n β) : Program n (α × β) := fun a =>
  match f a with
  | (none,b) => (none,b)
  | (some x,b) =>
    let z := g b
    (z.1.map (fun y => (x,y)),z.2)

variable {f : Program n α} {g : Program n β} {d e : Need} {P : α → Prop} {Q : β → Prop}

theorem Spec.success (hf : Spec f d P) {a : Store n} (ha : Valid a) :
    (∃ x, (f a).1 = some x ∧ P x) ↔ Fits a d := by
  have h := (hf a ha).2
  cases hx : (f a).1 with
  | none =>
    rw [hx,Outcome] at h
    simp [h]
  | some x =>
    rw [hx,Outcome] at h
    exact ⟨fun _ => h.1,fun _ => ⟨x,rfl,h.2⟩⟩

theorem Spec.failure (hf : Spec f d P) {a : Store n} (ha : Valid a) :
    (f a).1 = none ↔ ¬ Fits a d := by
  have h := (hf a ha).2
  cases hx : (f a).1 with
  | none =>
    rw [hx,Outcome] at h
    exact ⟨fun _ => h,fun _ => rfl⟩
  | some x =>
    rw [hx,Outcome] at h
    simp [h.1]

theorem Spec.sequence (hf : Spec f d P) (hg : Spec g e Q) :
    Spec (Pool.sequence f g) (peak d e) (fun z => P z.1 ∧ Q z.2) := by
  intro a ha
  have h := hf a ha
  unfold Pool.sequence
  rcases hx : f a with ⟨x | x,b⟩
  · rw [hx] at h
    exact ⟨h.1,fun ht => h.2 ((fits_peak a d e).mp ht).1⟩
  · rw [hx] at h
    have hb : Restored a b := h.1
    have hp : Fits a d ∧ P x := h.2
    have k := hg b (hb.valid ha)
    change Restored a (g b).2 ∧ Outcome a (peak d e) (fun z : α × β => P z.1 ∧ Q z.2)
      ((g b).1.map fun y => (x,y))
    rcases hy : g b with ⟨y | y,c⟩
    · rw [hy] at k
      exact ⟨hb.trans k.1,fun ht => k.2 ((hb.fits e).mpr ((fits_peak a d e).mp ht).2)⟩
    · rw [hy] at k
      have hq : Fits b e ∧ Q y := k.2
      exact ⟨hb.trans k.1,(fits_peak a d e).mpr ⟨hp.1,(hb.fits e).mp hq.1⟩,hp.2,hq.2⟩

end DyadicRank.Sieve.Pinned.Discovery.Pool
