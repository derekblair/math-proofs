import MathProofs.ATSPCore.Augment

/-! Explicit growth of signed Hungarian dual labels. The exponent is
quadratic in the assignment dimension, giving polynomial bit length. -/
noncomputable section
namespace ATSPCore.Hungarian
open Finset
open scoped Classical
variable {V : Type}

def Within (R U : Finset V) (d : Dual V) (b : ℤ) :=
  (∀ x ∈ R, |d.p x| ≤ b) ∧ (∀ y ∈ U, |d.q y| ≤ b)

def Priced (R U : Finset V) (w : Table V) (b : ℤ) :=
  ∀ x ∈ R, ∀ y ∈ U, |cost w x y| ≤ b

variable {t : Tree V} {R U D L : Finset V} {w : Table V} {b : ℤ} {a : Plan V}

lemma raise_bound {x y : V} (price : Priced R U w b) (d : Within R U t.d b)
    (hx : x ∈ R) (hy : y ∈ U) :
    Within R U (raiseDual t (slack w t (x,y))).d (4*b) := by
  have p := abs_le.mp (d.1 x hx)
  have q := abs_le.mp (d.2 y hy)
  have c := abs_le.mp (price _ hx _ hy)
  constructor
  · intro u hu
    have := abs_le.mp (d.1 _ hu)
    simp only [raiseDual,slack,abs_le]
    split <;> omega
  intro v hv
  have := abs_le.mp (d.2 _ hv)
  simp only [raiseDual,slack,abs_le]
  split <;> omega

theorem augment_bound (price : Priced R U w b) (sub : D ⊆ R)
    (inv : Inv w R U D L t) (d : Within R U t.d b) (hb : 0 ≤ b) {k : ℕ}
    (he : augment w U D L k t = some a) : Within R U a.d (4^k*b) := by
  induction k generalizing t b with
  | zero => simp [augment] at he
  | succ k ih =>
    rw [augment] at he
    cases hp : pick w U t with
    | none => rw [hp] at he; contradiction
    | some e =>
      obtain ⟨x,y⟩ := e
      let u := raiseDual t (slack w t (x,y))
      obtain ⟨inv',hx,hy,hn,h,eq⟩ := raise_inv inv sub hp
      have bound : Within R U u.d (4*b) := raise_bound price d (sub (inv'.rows hx)) hy
      rw [hp] at he
      change (if o : owner u D x y then augment w U D L k (grow u x y o.choose)
        else some (close u L x y)) = some a at he
      split at he
      next o =>
        have step := grow_inv inv' hx hn h eq o.choose_spec.1 o.choose_spec.2
        rw [pow_succ,mul_assoc]
        exact ih (fun i hi j hj => (price i hi j hj).trans (by omega)) step bound (by omega) he
      obtain rfl := Option.some.inj he
      have le : 4*b ≤ (4:ℤ)^(k+1)*b :=
        mul_le_mul_of_nonneg_right (by simpa using
          (pow_le_pow_right₀ (by norm_num : (1:ℤ) ≤ 4) (by omega : 1 ≤ k+1))) hb
      exact ⟨fun i hi => (bound.1 i hi).trans le,fun j hj => (bound.2 j hj).trans le⟩

theorem build_bound {l : List V} (price : Priced R U w b) (hb : 0 ≤ b)
    (nd : l.Nodup) (sub : l.toFinset ⊆ R) (he : build w U l = some a) :
    Within R U a.d (4^(l.length*(U.card+1))*((U.card+1:ℤ)*b)) := by
  induction l generalizing a with
  | nil =>
    rw [build] at he
    obtain rfl := Option.some.inj he
    simp only [List.length_nil,zero_mul,pow_zero,one_mul]
    constructor
    · intro i hi
      simp only [base,abs_neg,abs_of_nonneg (show 0 ≤ ∑ y ∈ U, |cost w i y| from
        sum_nonneg fun _ _ => abs_nonneg _)]
      calc
        _ ≤ ∑ _y ∈ U, b := sum_le_sum fun j hj => price _ hi _ hj
        _ ≤ _ := by simp [add_mul,hb]
    intro j _
    simp only [base,abs_zero]
    positivity
  | cons x l ih =>
    rw [List.toFinset_cons] at sub
    obtain ⟨hx,hl⟩ := List.nodup_cons.mp nd
    have inc := (insert_subset_iff.mp sub).2
    rw [build] at he
    cases e : build w U l with
    | none => simp [e] at he
    | some f =>
      have spec := build_spec (w := w) (U := U) hl inc
      rw [e] at spec
      have good : Good w R U l.toFinset f := spec
      rw [e,Option.bind_some] at he
      let b' : ℤ := 4^(l.length*(U.card+1))*((U.card+1:ℤ)*b)
      have le : b ≤ b' := by
        have h₁ : 1 ≤ (4:ℤ)^(l.length*(U.card+1)) := one_le_pow₀ (by norm_num)
        have h₂ : b ≤ (U.card+1:ℤ)*b := by rw [add_mul,one_mul]; nlinarith
        exact h₂.trans (le_mul_of_one_le_left (by positivity) h₁)
      have bound := augment_bound (b := b') (fun i hi j hj => (price i hi j hj).trans le)
        sub (seed_inv good (x := x) (by simpa using hx)) (ih hl inc e) (hb.trans le) he
      have pow : (4:ℤ)^(f.L.card+1) ≤ 4^(U.card+1) :=
        pow_le_pow_right₀ (by norm_num) (Nat.succ_le_succ (card_le_card good.sub))
      have upper := mul_le_mul_of_nonneg_right pow (hb.trans le)
      rw [List.length_cons,Nat.succ_mul,add_comm (l.length * _),pow_add,mul_assoc]
      exact ⟨fun i hi => (bound.1 i hi).trans upper,fun j hj => (bound.2 j hj).trans upper⟩

end ATSPCore.Hungarian
