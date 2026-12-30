import URMStorage

namespace URMForestLift.Reduction.Summary.Bits.Program.Post
open URMChoice
variable {b d w n : ℕ}

abbrev Entry (b : ℕ) := State b × Value Poly
abbrev File (b : ℕ) := List (Entry b)

def coeffBits (b d : ℕ) := attemptBits b + (branchBits b * d + 1)

def Valid (d w : ℕ) (p : Entry b) :=
  Good p.1 ∧ p.2.1.natAbs < 2^w ∧ p.2.2.natDegree ≤ d ∧
    ∀ k, (p.2.2.coeff k).natAbs < 2^(coeffBits b d)

def Fits (d w n : ℕ) (xs : File b) :=
  xs.length ≤ n ∧ ∀ p ∈ xs, Valid d w p

/-- One extra bit per row for the empty position, one sign bit
per integer, and d+1 coefficients including the constant term. -/
def rowBits (b d w : ℕ) :=
  stateBits b + ((w+1) + (coeffBits b d+1)*(d+1)) + 1

abbrev Signed (w : ℕ) := Bool × Fin (2^w)
abbrev Record (b d w : ℕ) :=
  Candidates b × Signed w × (Fin (d+1) → Signed (coeffBits b d))

def signed (z : ℤ) (h : z.natAbs < 2^w) : Signed w := (decide (z < 0),⟨z.natAbs,h⟩)

theorem signed_inj {x y : ℤ} {hx : x.natAbs < 2^w} {hy : y.natAbs < 2^w}
    (eq : signed x hx = signed y hy) : x = y := by
  have hp := congrArg Prod.fst eq
  have hm := congrArg (fun s : Signed w => s.2.val) eq
  simp only [signed,decide_eq_decide] at hp hm
  omega

def record (p : Entry b) (h : Valid d w p) : Record b d w :=
  (⟨⟨p.1.1,Nat.lt_succ_of_le h.1.2.1⟩,
    ⟨p.1.2.1,Nat.lt_succ_of_le h.1.2.2.1⟩,p.1.2.2⟩,
   signed p.2.1 h.2.1,fun i => signed (p.2.2.coeff i.val) (h.2.2.2 i.val))

theorem record_inj {p q : Entry b} {hp : Valid d w p} {hq : Valid d w q}
    (eq : record p hp = record q hq) : p = q := by
  have key : p.1 = q.1 := congrArg (fun r : Record b d w => forgetBounds r.1) eq
  refine Prod.ext key (Prod.ext (signed_inj (hx := hp.2.1) (hy := hq.2.1)
    (congrArg (fun r : Record b d w => r.2.1) eq)) ?_)
  apply Polynomial.ext
  intro i
  by_cases hi : i ≤ d
  · exact signed_inj (hx := hp.2.2.2 i) (hy := hq.2.2.2 i)
      (congrArg (fun r : Record b d w => r.2.2 ⟨i,Nat.lt_succ_of_le hi⟩) eq)
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp.2.2.1 (lt_of_not_ge hi)),
      Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq.2.2.1 (lt_of_not_ge hi))]

theorem record_count (b d w : ℕ) :
    Fintype.card (Option (Record b d w)) ≤ 2^(rowBits b d w) := by
  classical
  have key : Fintype.card (Candidates b) ≤ 2^(stateBits b) :=
    (candidates_bound b).trans (states_power b)
  have integer (u : ℕ) : Fintype.card (Signed u) = 2^(u+1) := by
    simp only [Signed,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,pow_succ,
      mul_comm 2]
  have le : Fintype.card (Record b d w) ≤
      2^(stateBits b + ((w+1) + (coeffBits b d+1)*(d+1))) := by
    rw [Fintype.card_prod,Fintype.card_prod,integer,Fintype.card_fun,integer,
      Fintype.card_fin,pow_add 2 (stateBits b),pow_add 2 (w+1),pow_mul 2 (coeffBits b d+1)]
    exact Nat.mul_le_mul_right _ key
  rw [Fintype.card_option,rowBits,pow_succ]
  have pos : 0 < 2^(stateBits b + ((w+1) + (coeffBits b d+1)*(d+1))) := by positivity
  omega

open Classical in
noncomputable def mark (d w : ℕ) (p : Entry b) : Option (Record b d w) :=
  if h : Valid d w p then some (record p h) else none

noncomputable def slots (d w n : ℕ) (xs : File b) (i : Fin n) :=
  xs[i.val]?.bind (mark d w)

theorem slots_inj {xs ys : File b} (hx : Fits d w n xs) (hy : Fits d w n ys)
    (eq : slots d w n xs = slots d w n ys) : xs = ys := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < n
  · have e := congrFun eq ⟨i,hi⟩
    change xs[i]?.bind (mark d w) = ys[i]?.bind (mark d w) at e
    cases a : xs[i]? with
    | none =>
      cases c : ys[i]? with
      | none => rfl
      | some q => simp [a,c,mark,hy.2 q (List.mem_of_getElem? c)] at e
    | some p =>
      have hp := hx.2 p (List.mem_of_getElem? a)
      cases c : ys[i]? with
      | none => simp [a,c,mark,hp] at e
      | some q =>
        have hq := hy.2 q (List.mem_of_getElem? c)
        simp [a,c,mark,hp,hq] at e
        exact congrArg some (record_inj e)
  · rw [List.getElem?_eq_none (hx.1.trans (Nat.le_of_not_gt hi)),List.getElem?_eq_none (hy.1.trans (Nat.le_of_not_gt hi))]

private theorem embed_slots {A : Type} [Fintype A] {m : ℕ} (n : ℕ)
    (h : Fintype.card A ≤ 2^m) :
    Nonempty ((Fin n → A) ↪ (Fin (n * m) → Bool)) := by
  classical
  apply Function.Embedding.nonempty_of_card_le
  rw [Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,
    Fintype.card_bool,mul_comm n,pow_mul]
  exact Nat.pow_le_pow_left h n

/-- A uniform lossless representation. The finite embedding is
existential. Constructing it is outside the stack transfer bill. -/
theorem packing (b d w n : ℕ) :
    ∃ pack : File b → List Bool, (∀ xs, (pack xs).length = n * rowBits b d w) ∧
      ∀ xs ys, Fits d w n xs → Fits d w n ys → pack xs = pack ys → xs = ys := by
  obtain ⟨enc⟩ := embed_slots n (record_count b d w)
  exact ⟨fun xs => List.ofFn (enc (slots d w n xs)),fun _ => List.length_ofFn,
    fun _ _ hx hy e => slots_inj hx hy (enc.injective (List.ofFn_injective e))⟩

end URMForestLift.Reduction.Summary.Bits.Program.Post

#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.signed_inj
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.record_inj
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.record_count
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.slots_inj
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.packing
