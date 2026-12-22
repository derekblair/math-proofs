import MathProofs.HasseJump.Coded

/-!
# Computing the universes of states

The universe `allStates b` has `2^{O(b log b)}` states, so it is not computed in time polynomial
in `b`. It is computed in time polynomial in `b` and a *padding* number `N ≥ Q b`, where
`Q b = (b + 4)^(2b + 4)` (`pts_statesP`), and so are the universes of all bags of fewer than `D`
positions (`pts_univP`). The padding itself is computed by repeated multiplication within an
explicit time bound polynomial in `Q D` (`runs_powF`).
-/

namespace HasseJump

open HasseTreedepth Param

/-! ### Bounds -/

/-- The padding: `(b + 4)^(2b + 4)`, which is `2^{O(b log b)}`. -/
def Q (b : ℕ) : ℕ := (b + 4) ^ (2 * b + 4)

theorem Q_mono {a b : ℕ} (h : a ≤ b) : Q a ≤ Q b :=
  (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))

/-- The size of the lists of length `k` with entries below `b`. -/
def vecBound (b k : ℕ) : ℕ := (b + 1) ^ k * (k * (b + 1) + 2) + 1

theorem csize_vecs (b k : ℕ) : csize (vecs b k) ≤ vecBound b k := by
  rw [csize_list, length_vecs]
  have h : ∀ l ∈ vecs b k, csize l ≤ k * (b + 1) + 1 := by
    intro l hl
    obtain ⟨hl1, hl2⟩ := (mem_vecs _ _ _).1 hl
    have := csize_le_of_entries hl2
    rw [hl1] at this
    nlinarith
  have h1 := sum_map_le_of_mem h
  rw [length_vecs] at h1
  have h2 : b ^ k ≤ (b + 1) ^ k := Nat.pow_le_pow_left (Nat.le_succ b) k
  have h3 : b ^ k * (k * (b + 1) + 1) ≤ (b + 1) ^ k * (k * (b + 1) + 1) :=
    Nat.mul_le_mul_right _ h2
  have h4 : (b + 1) ^ k * (k * (b + 1) + 2) = (b + 1) ^ k * (k * (b + 1) + 1) + (b + 1) ^ k := by
    ring
  unfold vecBound
  omega

theorem vecBound_mono {b j k : ℕ} (h : j ≤ k) : vecBound b j ≤ vecBound b k := by
  unfold vecBound
  have h1 : (b + 1) ^ j ≤ (b + 1) ^ k := Nat.pow_le_pow_right (by omega) h
  have h2 : j * (b + 1) + 2 ≤ k * (b + 1) + 2 := by nlinarith
  exact Nat.succ_le_succ (Nat.mul_le_mul h1 h2)

theorem vecBound_le_Q_aux {b c : ℕ} (hc : c ≤ b + 2) :
    vecBound c b ≤ Q b := by
  have hq : (b + 4) ^ (b + 2) ≤ Q b := Nat.pow_le_pow_right (by omega) (by omega)
  have h1 : (c + 1) ^ b ≤ (b + 4) ^ b := Nat.pow_le_pow_left (by omega) b
  have hX : b * (c + 1) + 2 + 1 ≤ (b + 4) ^ 2 := by nlinarith
  unfold vecBound
  calc (c + 1) ^ b * (b * (c + 1) + 2) + 1
      ≤ (b + 4) ^ b * (b * (c + 1) + 2) + (b + 4) ^ b := by
        have := Nat.mul_le_mul_right (b * (c + 1) + 2) h1
        have := Nat.one_le_pow b (b + 4) (by omega)
        omega
    _ = (b + 4) ^ b * (b * (c + 1) + 2 + 1) := by ring
    _ ≤ (b + 4) ^ b * (b + 4) ^ 2 := Nat.mul_le_mul_left _ hX
    _ = (b + 4) ^ (b + 2) := by rw [pow_add]
    _ ≤ Q b := hq

theorem vecBound_le_Q (b : ℕ) : vecBound (b + 1) b ≤ Q b ∧ vecBound 2 b ≤ Q b :=
  ⟨vecBound_le_Q_aux (by omega), vecBound_le_Q_aux (by omega)⟩

/-! ### Powers by repeated multiplication -/

/-- `m ^ k` by `k` multiplications. -/
def powF (m k : ℕ) : ℕ := (List.range k).foldl (fun acc _ => acc * m) 1

theorem powF_eq (m k : ℕ) : powF m k = m ^ k := by
  unfold powF
  induction k with
  | zero => rfl
  | succ k ih => rw [List.range_succ, List.foldl_append, ih]; simp [pow_succ]

theorem pow_le_pow_add_one (m : ℕ) {j k : ℕ} (h : j ≤ k) : m ^ j ≤ m ^ k + 1 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp
    · rw [zero_pow (by omega)]; exact Nat.zero_le _
  · exact (Nat.pow_le_pow_right hm h).trans (Nat.le_succ _)

theorem csize_range_le (k : ℕ) : csize (List.range k) ≤ (k + 1) ^ 2 := by
  have := csize_le_of_entries (l := List.range k) (m := k) fun x hx => List.mem_range.1 hx
  rw [List.length_range] at this
  nlinarith

section Time

variable {M : CostModel}

/-- **Powers within an explicit time**: `m ^ k` is computed within `g (m ^ k + m + k)` steps for
a polynomial `g`. -/
theorem runs_powF :
    ∃ (t : ℕ × ℕ → ℕ) (g : ℕ → ℕ), PolyBounded g ∧ M.Runs (fun q : ℕ × ℕ => powF q.1 q.2) t ∧
      ∀ q, t q ≤ g (q.1 ^ q.2 + q.1 + q.2) := by
  have hstep : PTS M fun q : ℕ × ℕ × ℕ => q.2.1 * q.1 := PTS.snd.fst'.mul PTS.fst
  obtain ⟨tin, C, e, ⟨C', e', hC'⟩, hrun⟩ := runs_foldl_bound hstep (E := fun q : ℕ × ℕ => q.1)
    (I := fun _ => 1) (L := fun q : ℕ × ℕ => List.range q.2) PTS.fst (PTS.const 1)
    (PTS.range' PTS.snd)
  have hr := hrun (fun q => q.1 ^ q.2 + 2) fun q k hk => by
    rw [List.take_range, csize_nat]
    have := powF_eq q.1 (min k q.2)
    unfold powF at this
    rw [this]
    have := pow_le_pow_add_one q.1 (min_le_right k q.2)
    omega
  refine ⟨_, fun z => C' * (z + 4) ^ e' + (z * (C * (z + 1 + (z + 2) + (z + 1) ^ 2 + 3) ^ e) + z + 1),
    ?_, hr, fun q => ?_⟩
  · have hA : PolyBounded fun z => z + 1 + (z + 2) + (z + 1) ^ 2 + 3 :=
      (((PolyBounded.id.add (PolyBounded.const 1)).add (PolyBounded.id.add (PolyBounded.const 2))).add
        ((PolyBounded.id.add (PolyBounded.const 1)).pow 2)).add (PolyBounded.const 3)
    have hB : PolyBounded fun z => C * (z + 1 + (z + 2) + (z + 1) ^ 2 + 3) ^ e :=
      (PolyBounded.const C).mul (hA.pow e)
    have hD : PolyBounded fun z => C' * (z + 4) ^ e' :=
      (PolyBounded.const C').mul ((PolyBounded.id.add (PolyBounded.const 4)).pow e')
    exact hD.add (((PolyBounded.id.mul hB).add PolyBounded.id).add (PolyBounded.const 1))
  · obtain ⟨m, k⟩ := q
    set z := m ^ k + m + k
    have h1 : tin (m, k) ≤ C' * (z + 4) ^ e' := (hC' _).trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (by simp only [csize_prod, csize_nat]; omega) _))
    have h2 : csize (List.range k) ≤ (z + 1) ^ 2 :=
      (csize_range_le k).trans (Nat.pow_le_pow_left (by omega) 2)
    have h3 : (List.range k).length ≤ z := by rw [List.length_range]; omega
    have h4 : C * (csize m + (m ^ k + 2) + csize (List.range k) + 3) ^ e ≤
        C * (z + 1 + (z + 2) + (z + 1) ^ 2 + 3) ^ e :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by rw [csize_nat]; omega) _)
    dsimp only
    have h5 := Nat.mul_le_mul h3 h4
    omega

end Time

/-! ### The universes on padded inputs -/

/-- One step of `vecs`: prepend every entry below `b`. -/
def vecsStep (b : ℕ) (acc : List (List ℕ)) : List (List ℕ) :=
  (List.range b).flatMap fun i => acc.map fun l => i :: l

theorem vecs_eq_fold (b k : ℕ) :
    vecs b k = (List.range k).foldl (fun acc _ => vecsStep b acc) [[]] := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.range_succ, List.foldl_append, ← ih]; rfl

/-- Padded inputs of `vecs`: `((b, k), N)` with `N` at least the size of the result. -/
abbrev VecIn := {q : (ℕ × ℕ) × ℕ // vecBound q.1.1 q.1.2 ≤ q.2}

instance : Code VecIn := Code.via Subtype.val Subtype.val_injective

/-- Padded inputs of the universes: `(b, N)` with `N ≥ Q b`. -/
abbrev StIn := {q : ℕ × ℕ // Q q.1 ≤ q.2}

instance : Code StIn := Code.via Subtype.val Subtype.val_injective

section Padded

variable {M : CostModel} {α : Type} [Code α]

theorem pts_vecsStep : PTS M fun q : ℕ × List (List ℕ) × ℕ => vecsStep q.1 q.2.1 :=
  (PTS.flatMap₂ (PTS.range' PTS.fst) (PTS.map₂ (F := fun r l => r.2 :: l) PTS.fst.snd'.fst'
    (PTS.cons' PTS.fst.snd' PTS.snd))).of_eq fun _ => rfl

theorem pts_vecsP : PTS M fun x : VecIn => vecs x.1.1.1 x.1.1.2 := by
  have hval : PTS M fun x : VecIn => x.1 :=
    (PTS.ident (M := M)).recode (g := fun x : VecIn => x.1) fun _ => rfl
  have h := pts_foldl_gen (pts_vecsStep (M := M)) (E := fun x : VecIn => x.1.1.1)
    (I := fun _ => [[]]) (L := fun x : VecIn => List.range x.1.1.2) hval.fst'.fst' (PTS.const _)
    (PTS.range' hval.fst'.snd') (S := csize) PolyIn.self fun x k _ => by
      rw [List.take_range, ← vecs_eq_fold]
      refine (csize_vecs _ _).trans ((vecBound_mono (min_le_right _ _)).trans (x.2.trans ?_))
      show x.1.2 ≤ csize x.1
      have := csize_snd_le x.1
      rw [csize_nat] at this
      omega
  exact h.of_eq fun x => vecs_eq_fold _ _

/-- A self-consistent code, checked position by position. -/
theorem pts_selfCons {B : α → ℕ} {G : α → List ℕ} (hB : PTS M B) (hG : PTS M G) :
    PTS M fun a => selfCons (B a) (G a) :=
  (pts_allB (PTS.range' hB) (PTS.eq' (PTS.getD' (pts_up hG) PTS.snd 0)
    (pts_cnt (pts_up hG) (pts_up hB) PTS.snd))).of_eq fun _ => rfl

theorem allStates_eq (b : ℕ) :
    allStates b = ((vecs (b + 1) b).filter (selfCons b)).flatMap fun g =>
      ((vecs 2 b).map fun l => l.map fun n => decide (n = 1)).flatMap fun ib =>
        ((vecs 2 b).map fun l => l.map fun n => decide (n = 1)).map fun ob => (⟨g, ib, ob⟩ : State) := by
  simp only [allStates, allCodes, bitVecs, beq_nat_eq_decide]

/-- **The universe of a bag in polynomial time on padded inputs.** -/
theorem pts_statesP : PTS M fun x : StIn => allStates x.1.1 := by
  have hval : PTS M fun x : StIn => x.1 :=
    (PTS.ident (M := M)).recode (g := fun x : StIn => x.1) fun _ => rfl
  have hb : PTS M fun x : StIn => x.1.1 := hval.fst'
  have hN : PTS M fun x : StIn => x.1.2 := hval.snd'
  have hv1 : PTS M fun x : StIn => (⟨((x.1.1 + 1, x.1.1), x.1.2),
      (vecBound_le_Q x.1.1).1.trans x.2⟩ : VecIn) :=
    (((hb.add (PTS.const 1)).pair hb).pair hN).recode fun _ => rfl
  have hv2 : PTS M fun x : StIn => (⟨((2, x.1.1), x.1.2),
      (vecBound_le_Q x.1.1).2.trans x.2⟩ : VecIn) :=
    (((PTS.const 2).pair hb).pair hN).recode fun _ => rfl
  have hV1 : PTS M fun x : StIn => vecs (x.1.1 + 1) x.1.1 := hv1.comp pts_vecsP
  have hV2 : PTS M fun x : StIn => vecs 2 x.1.1 := hv2.comp pts_vecsP
  have hcodes : PTS M fun x : StIn => (vecs (x.1.1 + 1) x.1.1).filter (selfCons x.1.1) :=
    PTS.filter₂ hV1 (pts_selfCons (pts_up hb) PTS.snd)
  have hbits : PTS M fun x : StIn => (vecs 2 x.1.1).map fun l => l.map fun n => decide (n = 1) :=
    PTS.map₂ (F := fun _ l => l.map fun n => decide (n = 1)) hV2
      (PTS.map₂ (F := fun _ n => decide (n = 1)) PTS.snd (PTS.eq' PTS.snd (PTS.const 1)))
  have hS : PTS M fun x : StIn => ((vecs (x.1.1 + 1) x.1.1).filter (selfCons x.1.1)).flatMap
      fun g => ((vecs 2 x.1.1).map fun l => l.map fun n => decide (n = 1)).flatMap fun ib =>
        ((vecs 2 x.1.1).map fun l => l.map fun n => decide (n = 1)).map
          fun ob => (⟨g, ib, ob⟩ : State) :=
    PTS.flatMap₂ hcodes (PTS.flatMap₂ (pts_up hbits)
      (PTS.map₂ (pts_up (pts_up hbits)) (pts_mk PTS.fst.fst'.snd' PTS.fst.snd' PTS.snd)))
  exact hS.of_eq fun x => allStates_eq _

/-- **The universes of all bags of fewer than `D` positions in polynomial time on padded
inputs.** -/
theorem pts_univP : PTS M fun x : StIn => (List.range x.1.1).map allStates := by
  have hval : PTS M fun x : StIn => x.1 :=
    (PTS.ident (M := M)).recode (g := fun x : StIn => x.1) fun _ => rfl
  have hmin : PTS M fun q : StIn × ℕ => bif decide (q.2 ≤ q.1.1.1) then q.2 else q.1.1.1 :=
    PTS.cond' (PTS.of_bool (PTS.le' PTS.snd (pts_up hval.fst')).1) PTS.snd
      (pts_up hval.fst')
  have hsub : PTS M fun q : StIn × ℕ =>
      (⟨(bif decide (q.2 ≤ q.1.1.1) then q.2 else q.1.1.1, q.1.1.2), by
        refine le_trans (Q_mono ?_) q.1.2
        cases h : decide (q.2 ≤ q.1.1.1)
        · exact le_refl _
        · exact of_decide_eq_true h⟩ : StIn) :=
    (hmin.pair (pts_up hval.snd')).recode fun _ => rfl
  have hst : PTS M fun q : StIn × ℕ =>
      allStates (bif decide (q.2 ≤ q.1.1.1) then q.2 else q.1.1.1) :=
    (hsub.comp pts_statesP).of_eq fun _ => rfl
  refine (PTS.map₂ (F := fun x b => allStates (bif decide (b ≤ x.1.1) then b else x.1.1))
    (PTS.range' hval.fst') hst).of_eq fun x => ?_
  refine List.map_congr_left fun b hb => ?_
  have : b ≤ x.1.1 := le_of_lt (List.mem_range.1 hb)
  simp [this]

end Padded

end HasseJump
