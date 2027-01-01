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

/-! ### The programme with the universes computed -/

/-- A valid input without universes: the rows of an asymmetric relation of arcs on `Fin n` and a
schedule of a forest on `Fin n`, read as numbers. -/
def ValidS (q : List (List Bool) × Schedule ℕ) : Prop :=
  ∃ (n : ℕ) (parent : Fin n → Option (Fin n)) (S' : Schedule (Fin n)),
    IsSched parent S' ∧ q.2 = mapS Fin.val S' ∧
    (∀ x y : Fin n, entry q.1 x y = true → entry q.1 y x = false)

/-- The valid inputs without universes. -/
abbrev SchedIn := {q : List (List Bool) × Schedule ℕ // ValidS q}

instance : Code SchedIn := Code.via Subtype.val Subtype.val_injective

/-- The largest number of ancestors of a vertex of the schedule. -/
def depth (q : List (List Bool) × Schedule ℕ) : ℕ := maxList (q.2.map fun p => p.2.length)

/-- The universes for the bags of the schedule: those of fewer than `depth + 2` positions. -/
def univOf (q : List (List Bool) × Schedule ℕ) : List (List State) :=
  (List.range (depth q + 2)).map allStates

theorem validIn_univOf {q : List (List Bool) × Schedule ℕ} (hq : ValidS q) :
    ValidIn (univOf q, q.1, q.2) := by
  obtain ⟨n, parent, S', hS, hSq, hasym⟩ := hq
  refine ⟨n, parent, S', hS, hSq, hasym, fun p hp => ?_, ?_⟩
  · have hmem : (p.1.val, p.2.map Fin.val) ∈ q.2 := by
      rw [hSq, mapS]; exact List.mem_map_of_mem hp
    have := le_maxList_of_mem (List.mem_map_of_mem (f := fun p : ℕ × List ℕ => p.2.length) hmem)
    simp only [List.length_map] at this
    show p.2.length + 1 < ((List.range (depth q + 2)).map allStates).length
    rw [List.length_map, List.length_range]
    unfold depth
    omega
  · show univOf q = (List.range (univOf q).length).map allStates
    rw [univOf, List.length_map, List.length_range]

/-- **The programme on a valid input, the universes computed.** -/
def runSched (x : SchedIn) : ℕ := runIn (univOf x.1, x.1.1, x.1.2)

theorem univBound_le_Q (D : ℕ) : univBound D ≤ Q D := by
  have h1 : D ^ D * 4 ^ D ≤ (D + 4) ^ (2 * D) := by
    rw [two_mul, pow_add]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_left (by omega) _)
  have h2 : 1 ≤ (D + 4) ^ (2 * D) := Nat.one_le_pow _ _ (by omega)
  have h3 : Q D = (D + 4) ^ (2 * D) * (D + 4) ^ 4 := by rw [Q, pow_add]
  have h4 : D * ((D + 4) ^ 2 + 1) + D + D + 1 ≤ (D + 4) ^ 4 := by
    have hy : D + 4 ≤ (D + 4) ^ 2 := by nlinarith
    have h44 : (D + 4) ^ 4 = (D + 4) ^ 2 * (D + 4) ^ 2 := by ring
    have := Nat.mul_le_mul_right ((D + 4) ^ 2) hy
    nlinarith
  unfold univBound
  rw [h3]
  have h5 := Nat.mul_le_mul_right ((D + 4) ^ 2 + 1) h1
  nlinarith

theorem le_Q (D : ℕ) : D + 4 ≤ Q D := by
  have : (D + 4) ^ 1 ≤ (D + 4) ^ (2 * D + 4) := Nat.pow_le_pow_right (by omega) (by omega)
  simpa [Q] using this

section Final

variable {M : CostModel}

theorem le_mul_pow {W a c e E : ℕ} (hW : 1 ≤ W) (ha : a ≤ W) (he : e ≤ E) :
    c * a ^ e ≤ c * W ^ E :=
  Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left ha e).trans (Nat.pow_le_pow_right hW he))

/-- **The running time of the programme, the universes computed in the cost model**: on a valid
input, in every cost model, at most `C · ((Q (d + 2) + 1) (s + 1))^E` steps, where `d` is the
largest number of ancestors of a vertex in the schedule, `s` the size of the code of the input,
and `Q (d + 2) = (d + 6)^(2d + 8)`, which is `2^{O(d log d)}`. -/
theorem runSched_time (M : CostModel) :
    ∃ (t : SchedIn → ℕ) (C E : ℕ), M.Runs runSched t ∧
      ∀ x : SchedIn, t x ≤ C * ((Q (depth x.1 + 2) + 1) * (csize x.1 + 1)) ^ E := by
  have hval : PTS M fun x : SchedIn => x.1 :=
    (PTS.ident (M := M)).recode (g := fun x : SchedIn => x.1) fun _ => rfl
  have hD : PTS M fun x : SchedIn => depth x.1 + 2 :=
    (pts_maxList (PTS.map₂ (F := fun _ p => p.2.length) hval.snd'
      (PTS.length' PTS.snd.snd'))).add (PTS.const 2) |>.of_eq fun _ => rfl
  have hA : PTS M fun x : SchedIn => (depth x.1 + 2 + 4, 2 * (depth x.1 + 2) + 4) :=
    (hD.add (PTS.const 4)).pair (((PTS.const 2).mul hD).add (PTS.const 4))
  obtain ⟨t1, hr1, C1, e1, hC1⟩ := hD.1
  obtain ⟨tA, hrA, CA, eA, hCA⟩ := hA.1
  obtain ⟨tv, hrv, Cv, ev, hCv⟩ := hval.1
  obtain ⟨tp, g, ⟨Cg, eg, hCg⟩, hrp, hbp⟩ := runs_powF (M := M)
  obtain ⟨tU, hrU, CU, eU, hCU⟩ := (pts_univP (M := M)).1
  obtain ⟨tr, Cr, er, hrr, hbr⟩ := runIn_time M
  have hN := M.comp hrA hrp
  have hDN := M.pair hr1 hN
  have hy := M.recode hDN (g := fun x : SchedIn => (⟨(depth x.1 + 2,
      powF (depth x.1 + 2 + 4) (2 * (depth x.1 + 2) + 4)),
      (le_of_eq (powF_eq _ _).symm : Q _ ≤ _)⟩ : StIn))
    fun _ => rfl
  have hUx := M.comp hy hrU
  have hpair := M.pair hUx hrv
  have hy' := M.recode hpair (g := fun x : SchedIn =>
      (⟨(univOf x.1, x.1.1, x.1.2), validIn_univOf x.2⟩ : ValidRunIn)) fun _ => rfl
  have hfin := M.comp hy' hrr
  refine ⟨_, Cg * 4 ^ eg + C1 + CA + CU * 4 ^ eU + Cv + Cr * 2 ^ er,
    e1 + eA + eg + eU + ev + er, hfin, fun x => ?_⟩
  set d := depth x.1 + 2
  set P := Q d
  set z := csize x.1
  set W := (P + 1) * (z + 1)
  set E := e1 + eA + eg + eU + ev + er
  have hP4 : d + 4 ≤ P := le_Q d
  have hW1 : 1 ≤ W := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  have hzW : z + 1 ≤ W := Nat.le_mul_of_pos_left _ (by omega)
  have hPW : P + 1 ≤ W := Nat.le_mul_of_pos_right _ (by omega)
  have hcx : csize x = z := rfl
  -- the six terms
  have b1 : t1 x ≤ C1 * W ^ E := (hC1 x).trans (le_mul_pow hW1 (by rw [hcx]; exact hzW) (by omega))
  have bA : tA x ≤ CA * W ^ E := (hCA x).trans (le_mul_pow hW1 (by rw [hcx]; exact hzW) (by omega))
  have bv : tv x ≤ Cv * W ^ E := (hCv x).trans (le_mul_pow hW1 (by rw [hcx]; exact hzW) (by omega))
  have bp : tp (d + 4, 2 * d + 4) ≤ Cg * 4 ^ eg * W ^ E := by
    refine (hbp _).trans ((hCg _).trans ?_)
    have hpw : (d + 4) ^ (2 * d + 4) = P := rfl
    simp only [hpw]
    have : P + (d + 4) + (2 * d + 4) + 1 ≤ 4 * W := by omega
    calc Cg * (P + (d + 4) + (2 * d + 4) + 1) ^ eg ≤ Cg * (4 * W) ^ eg :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left this _)
      _ = Cg * 4 ^ eg * W ^ eg := by rw [mul_pow]; ring
      _ ≤ Cg * 4 ^ eg * W ^ E := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hW1 (by omega))
  have bU : ∀ y : StIn, y.1.1 = d → y.1.2 = P → tU y ≤ CU * 4 ^ eU * W ^ E := by
    intro y h1 h2
    refine (hCU y).trans ?_
    have hcy : csize y = d + 1 + (P + 1) + 1 := by
      show csize y.1 = _
      rw [show y.1 = (y.1.1, y.1.2) from rfl, csize_prod, csize_nat, csize_nat, h1, h2]
    rw [hcy]
    calc CU * (d + 1 + (P + 1) + 1 + 1) ^ eU ≤ CU * (4 * W) ^ eU :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ = CU * 4 ^ eU * W ^ eU := by rw [mul_pow]; ring
      _ ≤ CU * 4 ^ eU * W ^ E := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hW1 (by omega))
  have br : ∀ y : ValidRunIn, y.1.1.length = d → y.1.2 = x.1 → tr y ≤ Cr * 2 ^ er * W ^ E := by
    intro y h1 h2
    refine (hbr y).trans ?_
    rw [h1, h2]
    have hu := univBound_le_Q d
    calc Cr * (univBound d + 2) ^ er * (z + 1) ^ er ≤ Cr * (2 * (P + 1)) ^ er * (z + 1) ^ er :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
      _ = Cr * 2 ^ er * ((P + 1) * (z + 1)) ^ er := by rw [mul_pow, mul_pow]; ring
      _ ≤ Cr * 2 ^ er * W ^ E := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hW1 (by omega))
  have hU' := bU ⟨(d, powF (d + 4) (2 * d + 4)), (le_of_eq (powF_eq _ _).symm : Q _ ≤ _)⟩ rfl
    (powF_eq _ _)
  have hr' := br ⟨(univOf x.1, x.1.1, x.1.2), validIn_univOf x.2⟩
    (by simp [univOf, d]) rfl
  have : (Cg * 4 ^ eg + C1 + CA + CU * 4 ^ eU + Cv + Cr * 2 ^ er) * W ^ E =
      Cg * 4 ^ eg * W ^ E + C1 * W ^ E + CA * W ^ E + CU * 4 ^ eU * W ^ E + Cv * W ^ E +
        Cr * 2 ^ er * W ^ E := by ring
  omega

/-- The programme as a parameterized computation, the universes computed: the parameter is the
largest number of ancestors of a vertex in the schedule. -/
def schedProblem : Parameterized where
  I := SchedIn
  size x := csize x.1
  param x := depth x.1

/-- **The programme is FPT in every cost model**, with the bound `C · (Q (d + 2) + 1)^E` on the
parameter part, `Q (d + 2) = (d + 6)^(2d + 8)`. -/
theorem fpt_runSched (M : CostModel) : FPTComputable M schedProblem runSched := by
  obtain ⟨t, C, E, ht, hb⟩ := runSched_time M
  exact ⟨t, ht, fun d => C * (Q (d + 2) + 1) ^ E, E, fun x => (hb x).trans (le_of_eq (by
    show C * ((Q (depth x.1 + 2) + 1) * (csize x.1 + 1)) ^ E =
      C * (Q (depth x.1 + 2) + 1) ^ E * (csize x.1 + 1) ^ E
    rw [mul_pow, Nat.mul_assoc]))⟩

end Final

/-- **The programme with the universes computed is the greatest number of bumps**, on a
schedule of an elimination forest of the covers of a strict order on `Fin n`, read as numbers,
with the covers read from rows. -/
theorem runSched_eq_maxBumps {n : ℕ} (hn : 0 < n) {lt : Fin n → Fin n → Prop} [DecidableRel lt]
    [IsStrictOrder (Fin n) lt] {parent : Fin n → Option (Fin n)} {S' : Schedule (Fin n)}
    (hcomp : ∀ x y, coversB lt x y = true → Anc parent x y ∨ Anc parent y x)
    (hS : IsSched parent S') (x : SchedIn) (hSq : x.1.2 = mapS Fin.val S')
    (hR : ∀ a b : Fin n, entry x.1.1 a b = coversB lt a b) :
    runSched x = maxBumps (R := lt) Finset.univ := by
  have hlen : ∀ p ∈ S', p.2.length + 1 < (univOf x.1).length := by
    intro p hp
    have hmem : (p.1.val, p.2.map Fin.val) ∈ x.1.2 := by
      rw [hSq, mapS]; exact List.mem_map_of_mem hp
    have := le_maxList_of_mem (List.mem_map_of_mem (f := fun p : ℕ × List ℕ => p.2.length) hmem)
    simp only [List.length_map] at this
    rw [univOf, List.length_map, List.length_range]
    unfold depth
    omega
  exact runIn_eq_maxBumps (q := (univOf x.1, x.1.1, x.1.2)) hn hcomp hS hSq hR hlen
    (by show univOf x.1 = _; rw [univOf, List.length_map, List.length_range])

end HasseJump
