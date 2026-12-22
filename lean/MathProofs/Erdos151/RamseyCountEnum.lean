import MathProofs.Erdos151.RamseyCountPack

/-! The enumeration of the profiles with fixed degrees.

A state names the remaining pairs of marks `ps`, the degrees at the six marks
that the pairs already placed use (`done`, packed in base sixteen), the numbers
of pairs left at the marks (`cs`, the packed numbers for `ps` and its tails) and
the packed profile of the pairs already placed (`acc`). At a pair the
multiplicity runs from zero to the smaller remaining degree at its two marks;
a state is kept when every remaining degree fits into the pairs left at its
mark, six to a pair. The children are visited in this order, and every leaf
`acc` must be the next member of the list `o`. Results flow up: no list of
results is built. `Cnt.enum_spec` proves the enumeration complete. -/
open Finset
open scoped Classical
namespace Erdos151
open Frozen

/-- The weight of a pair in the packed degrees. -/
def Cnt.w (p : Fin 6 × Fin 6) : ℕ := 16 ^ (p.1 : ℕ) + 16 ^ (p.2 : ℕ)

/-- The weight of a pair in a packed profile. -/
def Cnt.v (p : Fin 6 × Fin 6) : ℕ := 256 ^ (2 ^ (p.1 : ℕ) + 2 ^ (p.2 : ℕ))

/-- The numbers of pairs of a list at the six marks, packed in base sixteen. -/
def Cnt.cntP (ps : List (Fin 6 × Fin 6)) : ℕ :=
  Cnt.packL 16 ((List.finRange 6).map fun a : Fin 6 => ((a : ℕ), Multi.rem ps a))

/-- The packed numbers of pairs of a list and of all its tails. -/
def Cnt.cntsOf : List (Fin 6 × Fin 6) → List ℕ
  | [] => [Cnt.cntP []]
  | p :: ps => Cnt.cntP (p :: ps) :: Cnt.cntsOf ps

/-- The head of a list of numbers, zero for the empty list. -/
def Cnt.hd : List ℕ → ℕ
  | [] => 0
  | c :: _ => c

/-- The tail of a list of numbers. -/
def Cnt.tl : List ℕ → List ℕ
  | [] => []
  | _ :: cs => cs

/-- The digits of the degrees already placed are those of the target. -/
def Cnt.same (d done : ℕ) : Bool :=
  decide (Cnt.dig 16 d 0 = Cnt.dig 16 done 0 ∧ Cnt.dig 16 d 1 = Cnt.dig 16 done 1 ∧
    Cnt.dig 16 d 2 = Cnt.dig 16 done 2 ∧ Cnt.dig 16 d 3 = Cnt.dig 16 done 3 ∧
    Cnt.dig 16 d 4 = Cnt.dig 16 done 4 ∧ Cnt.dig 16 d 5 = Cnt.dig 16 done 5)

/-- The remaining degrees fit into the pairs left at their marks, six to a pair. -/
def Cnt.feas (d done c : ℕ) : Bool :=
  decide (Cnt.dig 16 d 0 - Cnt.dig 16 done 0 ≤ 6 * Cnt.dig 16 c 0 ∧
    Cnt.dig 16 d 1 - Cnt.dig 16 done 1 ≤ 6 * Cnt.dig 16 c 1 ∧
    Cnt.dig 16 d 2 - Cnt.dig 16 done 2 ≤ 6 * Cnt.dig 16 c 2 ∧
    Cnt.dig 16 d 3 - Cnt.dig 16 done 3 ≤ 6 * Cnt.dig 16 c 3 ∧
    Cnt.dig 16 d 4 - Cnt.dig 16 done 4 ≤ 6 * Cnt.dig 16 c 4 ∧
    Cnt.dig 16 d 5 - Cnt.dig 16 done 5 ≤ 6 * Cnt.dig 16 c 5)

/-- The largest multiplicity of a pair that the remaining degrees at its marks allow. -/
def Cnt.cap (d done : ℕ) (p : Fin 6 × Fin 6) : ℕ :=
  Nat.min (Cnt.dig 16 d (p.1 : ℕ) - Cnt.dig 16 done (p.1 : ℕ))
    (Cnt.dig 16 d (p.2 : ℕ) - Cnt.dig 16 done (p.2 : ℕ))

/-- The enumeration. Every complete leaf below the state must have its
profile `acc` in `o`; a state that fails the test, or a pair above the smaller
remaining degree, accepts. -/
def Cnt.enum (d : ℕ) : List (Fin 6 × Fin 6) → ℕ → List ℕ → ℕ → List ℕ → Bool
  | [], done, _, acc, o => if Cnt.same d done then o.contains acc else true
  | p :: ps, done, cs, acc, o =>
      if Cnt.feas d done (Cnt.hd cs) then
        List.foldl
          (fun r m => r && if m ≤ Cnt.cap d done p then
            Cnt.enum d ps (done + m * Cnt.w p) (Cnt.tl cs) (acc + m * Cnt.v p) o else true)
          (Cnt.enum d ps done (Cnt.tl cs) acc o) [1, 2, 3, 4, 5, 6]
      else true

/-! ### The state of a child -/

/-- Placing the multiplicity `m` of a pair raises the digits of the degrees at
the two marks of the pair and leaves the other digits. -/
theorem Cnt.dig_done_child (done m a₁ a₂ x : ℕ) (hne : a₁ ≠ a₂)
    (h₁ : Cnt.dig 16 done a₁ + m < 16) (h₂ : Cnt.dig 16 done a₂ + m < 16) :
    Cnt.dig 16 (done + m * (16 ^ a₁ + 16 ^ a₂)) x =
      Cnt.dig 16 done x + (if x = a₁ ∨ x = a₂ then m else 0) := by
  have hP : done + m * (16 ^ a₁ + 16 ^ a₂) = m * 16 ^ a₁ + (m * 16 ^ a₂ + done) := by ring
  rw [hP]
  have e2 : Cnt.dig 16 (m * 16 ^ a₂ + done) a₁ = Cnt.dig 16 done a₁ :=
    Cnt.dig_add_pow_ne 16 m done (by norm_num) (fun e => hne e.symm) h₂
  by_cases hx1 : x = a₁
  · rw [hx1, Cnt.dig_add_pow 16 m _ a₁ (by norm_num), e2]
    have h3 : m + Cnt.dig 16 done a₁ < 16 := by omega
    rw [Nat.mod_eq_of_lt h3]
    simp only [true_or, ite_true]
    omega
  · by_cases hx2 : x = a₂
    · rw [hx2]
      have hZ : Cnt.dig 16 (m * 16 ^ a₂ + done) a₁ + m < 16 := by
        rw [e2]
        omega
      rw [Cnt.dig_add_pow_ne 16 m _ (by norm_num) hne hZ, Cnt.dig_add_pow 16 m done a₂ (by norm_num)]
      have h3 : m + Cnt.dig 16 done a₂ < 16 := by omega
      rw [Nat.mod_eq_of_lt h3]
      simp only [or_true, ite_true]
      omega
    · have hZ : Cnt.dig 16 (m * 16 ^ a₂ + done) a₁ + m < 16 := by
        rw [e2]
        omega
      rw [Cnt.dig_add_pow_ne 16 m _ (by norm_num) (fun e => hx1 e.symm) hZ,
        Cnt.dig_add_pow_ne 16 m done (by norm_num) (fun e => hx2 e.symm) h₂]
      simp only [hx1, hx2, false_or, ite_false, add_zero]

/-- The numbers of pairs are below the base when the list is short. -/
theorem Multi.rem_lt {ps : List (Fin 6 × Fin 6)} (h : ps.length < 16) (a : Fin 6) : Multi.rem ps a < 16 := by
  unfold Multi.rem
  have := List.length_filter_le (fun q : Fin 6 × Fin 6 => decide (q.1 = a ∨ q.2 = a)) ps
  omega

/-- The digit of the packed numbers of pairs at a mark is the number of pairs of the list at the mark. -/
theorem Cnt.dig_cntP {ps : List (Fin 6 × Fin 6)} (h : ps.length < 16) (a : Fin 6) :
    Cnt.dig 16 (Cnt.cntP ps) (a : ℕ) = Multi.rem ps a := by
  unfold Cnt.cntP
  refine Cnt.dig_packL_mem 16 (by norm_num) _ ?_ ?_ ((a : ℕ), Multi.rem ps a) ?_
  · unfold Cnt.keys
    rw [List.map_map]
    exact (List.nodup_finRange 6).map (fun b c hbc => Fin.val_injective hbc)
  · intro q hq
    simp only [List.mem_map] at hq
    obtain ⟨b, _, hb⟩ := hq
    rw [← hb]
    exact Multi.rem_lt h b
  · exact List.mem_map_of_mem (List.mem_finRange a)

/-- The degree that a symmetric multiplicity still needs at a mark is at most
six per pair left at the mark. -/
theorem Multi.rest_le6 {ν : Fin 6 → Fin 6 → ℕ} (h : Multi ν) (h6 : ∀ a b, ν a b ≤ 6) :
    ∀ ps : List (Fin 6 × Fin 6), ps.Nodup → (∀ q ∈ ps, q.1 ≠ q.2) → (∀ q ∈ ps, (q.2, q.1) ∉ ps) →
      ∀ a, Multi.rest ps ν a ≤ 6 * Multi.rem ps a := by
  intro ps
  induction ps with
  | nil => intro _ _ _ a; simp [Multi.rest, Multi.rem]
  | cons p ps ih =>
      intro hnd hne hmir a
      obtain ⟨h1, h2⟩ := List.nodup_cons.mp hnd
      have hp : p.1 ≠ p.2 := hne p (List.mem_cons_self ..)
      have m1 : p ∉ ps := h1
      have m2 : (p.2, p.1) ∉ ps :=
        fun m => hmir p (List.mem_cons_self ..) (List.mem_cons.mpr (Or.inr m))
      have hmir' : ∀ q ∈ ps, (q.2, q.1) ∉ ps :=
        fun q hq hm => hmir q (List.mem_cons_of_mem _ hq) (List.mem_cons.mpr (Or.inr hm))
      have ihl := ih h2 (fun q hq => hne q (List.mem_cons_of_mem _ hq)) hmir' a
      rw [Multi.rest_cons h hp m1 m2 a, Multi.rem_cons]
      have hle : ν p.1 p.2 ≤ 6 := h6 p.1 p.2
      by_cases ha : a = p.1 ∨ a = p.2
      · have ha' : p.1 = a ∨ p.2 = a := ha.imp Eq.symm Eq.symm
        simp only [ha, ha', ite_true]
        omega
      · have ha' : ¬ (p.1 = a ∨ p.2 = a) := fun hc => ha (hc.imp Eq.symm Eq.symm)
        simp only [ha, ha', ite_false]
        omega

/-! ### The chain of multiplicities -/

/-- A chain of conjunctions is the initial value and the conjunction of the steps. -/
theorem List.foldl_and (f : ℕ → Bool) (l : List ℕ) (a : Bool) :
    List.foldl (fun r m => r && f m) a l = (a && l.all f) := by
  induction l generalizing a with
  | nil => simp
  | cons m l ih => simp [List.foldl_cons, ih, Bool.and_assoc]

/-- Accepting is monotone in the set of profiles. -/
theorem Cnt.enum_mono (d : ℕ) :
    ∀ (ps : List (Fin 6 × Fin 6)) (done : ℕ) (cs : List ℕ) (acc : ℕ) {o o' : List ℕ},
      (∀ c ∈ o, c ∈ o') → Cnt.enum d ps done cs acc o = true → Cnt.enum d ps done cs acc o' = true := by
  intro ps
  induction ps with
  | nil =>
      intro done cs acc o o' hsub h
      rw [Cnt.enum] at h ⊢
      by_cases hs : Cnt.same d done = true
      · simp only [hs, ite_true] at h ⊢
        rw [List.contains_iff_mem] at h
        exact List.contains_iff_mem.mpr (hsub _ h)
      · simp only [hs, Bool.false_eq_true, ite_false] at h ⊢
  | cons p ps ih =>
      intro done cs acc o o' hsub h
      rw [Cnt.enum] at h ⊢
      by_cases hf : Cnt.feas d done (Cnt.hd cs) = true
      · simp only [hf, ite_true] at h ⊢
        rw [List.foldl_and, Bool.and_eq_true] at h ⊢
        obtain ⟨h0, hsteps⟩ := h
        refine ⟨ih done (Cnt.tl cs) acc hsub h0, ?_⟩
        rw [List.all_eq_true] at hsteps ⊢
        intro m hm
        have hm' := hsteps m hm
        by_cases hmc : m ≤ Cnt.cap d done p
        · simp only [hmc, ite_true] at hm' ⊢
          exact ih _ _ _ hsub hm'
        · simp only [hmc, ite_false]
      · simp only [hf, Bool.false_eq_true, ite_false] at h ⊢

/-! ### The enumeration is complete -/

/-- The enumeration is complete. When a state comes from a symmetric profile
`ν` with multiplicities at most six whose degrees are the digits of `d` (at
most seven each), the leaf of the profile below the state is accepted, so its
profile is a member of `o`. -/
theorem Cnt.enum_spec (d : ℕ) :
    ∀ (ps : List (Fin 6 × Fin 6)) (done : ℕ) (cs : List ℕ) (acc : ℕ) (o : List ℕ),
      ps.length < 16 → cs = Cnt.cntsOf ps →
      Cnt.enum d ps done cs acc o = true →
      ∀ ν : Fin 6 → Fin 6 → ℕ, (∀ a b, ν a b ≤ 6) → (∀ a b, ν a b = ν b a) → (∀ a, ν a a = 0) →
        (∀ a : Fin 6, Cnt.dig 16 done (a : ℕ) + Multi.rest ps ν a = Cnt.dig 16 d (a : ℕ)) →
        ps.Nodup → (∀ q ∈ ps, q.1 ≠ q.2) → (∀ q ∈ ps, (q.2, q.1) ∉ ps) →
        (∀ a : Fin 6, Cnt.dig 16 d (a : ℕ) ≤ 7) →
        ∃ c' ∈ o, acc + Cnt.packPairs ν ps = c' := by
  intro ps
  induction ps with
  | nil =>
      intro done cs acc o _ _ h ν _ _ _ hd _ _ _ _
      have h0 : ∀ a : Fin 6, Cnt.dig 16 d (a : ℕ) = Cnt.dig 16 done (a : ℕ) := by
        intro a
        have hz : Multi.rest [] ν a = 0 := by simp [Multi.rest]
        have hda := hd a
        rw [hz, add_zero] at hda
        exact hda.symm
      have hsame : Cnt.same d done = true := by
        unfold Cnt.same
        rw [decide_eq_true_eq]
        exact ⟨h0 0, h0 1, h0 2, h0 3, h0 4, h0 5⟩
      rw [Cnt.enum] at h
      simp only [hsame, ite_true, List.contains_iff_mem] at h
      exact ⟨acc, h, by simp [Cnt.packPairs, Cnt.packL]⟩
  | cons p ps ih =>
      intro done cs acc o hlen hcs h ν h6 hsym hloop hd hnd hne hmir hd7
      have hct : Cnt.tl cs = Cnt.cntsOf ps := by rw [hcs]; rfl
      have hch : Cnt.hd cs = Cnt.cntP (p :: ps) := by rw [hcs]; rfl
      have hl : ps.length + 1 < 16 := by
        simpa [List.length_cons] using hlen
      have hlen' : ps.length < 16 := by omega
      have hp : p.1 ≠ p.2 := hne p (List.mem_cons_self ..)
      obtain ⟨h1, h2⟩ := List.nodup_cons.mp hnd
      have hm1 : p ∉ ps := h1
      have hm2 : (p.2, p.1) ∉ ps :=
        fun m => hmir p (List.mem_cons_self ..) (List.mem_cons.mpr (Or.inr m))
      have hmir' : ∀ q ∈ ps, (q.2, q.1) ∉ ps :=
        fun q hq hm => hmir q (List.mem_cons_of_mem _ hq) (List.mem_cons.mpr (Or.inr hm))
      have hne' : ∀ q ∈ ps, q.1 ≠ q.2 := fun q hq => hne q (List.mem_cons_of_mem _ hq)
      have hmulti : Multi ν := ⟨hsym, hloop⟩
      have hdig : ∀ a : Fin 6, Cnt.dig 16 done (a : ℕ) ≤ 7 := by
        intro a
        calc Cnt.dig 16 done (a : ℕ) ≤ Cnt.dig 16 done (a : ℕ) + Multi.rest (p :: ps) ν a :=
              Nat.le_add_right _ _
          _ = Cnt.dig 16 d (a : ℕ) := hd a
          _ ≤ 7 := hd7 a
      have hrest : ∀ a : Fin 6, Cnt.dig 16 d (a : ℕ) - Cnt.dig 16 done (a : ℕ) =
          Multi.rest (p :: ps) ν a := by
        intro a
        have h1 : Cnt.dig 16 d (a : ℕ) = Multi.rest (p :: ps) ν a + Cnt.dig 16 done (a : ℕ) := by
          rw [Nat.add_comm]
          exact (hd a).symm
        exact Nat.sub_eq_of_eq_add h1
      have hfeas : Cnt.feas d done (Cnt.hd cs) = true := by
        unfold Cnt.feas
        rw [decide_eq_true_eq, hch]
        have hle := Multi.rest_le6 hmulti h6 (p :: ps) hnd hne hmir
        have mk (i : Fin 6) : Cnt.dig 16 d (i : ℕ) - Cnt.dig 16 done (i : ℕ) ≤
            6 * Cnt.dig 16 (Cnt.cntP (p :: ps)) (i : ℕ) := by
          rw [Cnt.dig_cntP hlen i, hrest i]
          exact hle i
        exact ⟨mk 0, mk 1, mk 2, mk 3, mk 4, mk 5⟩
      have hcap : ν p.1 p.2 ≤ Cnt.cap d done p := by
        unfold Cnt.cap
        rw [hrest p.1, hrest p.2, Multi.rest_cons hmulti hp hm1 hm2 p.1,
          Multi.rest_cons hmulti hp hm1 hm2 p.2]
        simp only [true_or, or_true, ite_true]
        exact Nat.le_min.mpr ⟨Nat.le_add_left (ν p.1 p.2) (Multi.rest ps ν p.1),
          Nat.le_add_left (ν p.1 p.2) (Multi.rest ps ν p.2)⟩
      rw [Cnt.enum] at h
      simp only [hfeas, ite_true, List.foldl_and, Bool.and_eq_true] at h
      obtain ⟨h0, hsteps⟩ := h
      rw [List.all_eq_true] at hsteps
      have m6 : ν p.1 p.2 ≤ 6 := h6 p.1 p.2
      rcases Nat.eq_zero_or_pos (ν p.1 p.2) with hm0 | hmpos
      · have hd0 : ∀ a : Fin 6, Cnt.dig 16 done (a : ℕ) + Multi.rest ps ν a = Cnt.dig 16 d (a : ℕ) := by
          intro a
          have hda := hd a
          rw [Multi.rest_cons hmulti hp hm1 hm2 a] at hda
          by_cases ha : a = p.1 ∨ a = p.2
          · simp only [ha, ite_true, hm0, add_zero] at hda
            exact hda
          · simp only [ha, ite_false] at hda
            exact hda
        obtain ⟨c', hc', hacc⟩ :=
          ih done (Cnt.tl cs) acc o hlen' hct h0 ν h6 hsym hloop hd0 h2 hne' hmir' hd7
        refine ⟨c', hc', ?_⟩
        rw [Cnt.packPairs_cons, hm0, zero_mul, zero_add]
        exact hacc
      · obtain ⟨hm, hm'⟩ : ∃ m, ν p.1 p.2 = m + 1 := ⟨ν p.1 p.2 - 1, by omega⟩
        have hmem : ν p.1 p.2 ∈ [1, 2, 3, 4, 5, 6] := by
          simp only [List.mem_cons, List.not_mem_nil]
          omega
        have hstep := hsteps _ hmem
        simp only [hcap, ite_true] at hstep
        have hdx : ∀ a : Fin 6,
            Cnt.dig 16 (done + ν p.1 p.2 * Cnt.w p) (a : ℕ) + Multi.rest ps ν a = Cnt.dig 16 d (a : ℕ) := by
          intro a
          have hb : ∀ b : Fin 6, Cnt.dig 16 done (b : ℕ) + ν p.1 p.2 < 16 := by
            intro b
            calc Cnt.dig 16 done (b : ℕ) + ν p.1 p.2 ≤ 7 + 6 := Nat.add_le_add (hdig b) (h6 p.1 p.2)
              _ < 16 := by decide
          have hdig' : Cnt.dig 16 (done + ν p.1 p.2 * (16 ^ (p.1 : ℕ) + 16 ^ (p.2 : ℕ))) (a : ℕ) =
              Cnt.dig 16 done (a : ℕ) +
                (if (a : ℕ) = (p.1 : ℕ) ∨ (a : ℕ) = (p.2 : ℕ) then ν p.1 p.2 else 0) :=
            Cnt.dig_done_child done (ν p.1 p.2) (p.1 : ℕ) (p.2 : ℕ) (a : ℕ)
              (fun e => hp (Fin.val_inj.mp e)) (hb p.1) (hb p.2)
          have hda := hd a
          rw [Multi.rest_cons hmulti hp hm1 hm2 a] at hda
          have e1 : done + ν p.1 p.2 * Cnt.w p =
              done + ν p.1 p.2 * (16 ^ (p.1 : ℕ) + 16 ^ (p.2 : ℕ)) := rfl
          rw [e1, hdig']
          by_cases ha : a = p.1
          · simp only [ha, true_or, ite_true] at hda ⊢
            rw [Nat.add_assoc, Nat.add_comm (ν p.1 p.2) (Multi.rest ps ν p.1)]
            exact hda
          · by_cases ha2 : a = p.2
            · have hne' : ¬ ((p.2 : ℕ) = (p.1 : ℕ)) := fun e => hp (Fin.val_inj.mp e).symm
              have hne'' : ¬ (p.2 = p.1) := fun e => hp e.symm
              simp only [ha2, hne', hne'', or_true, ite_true] at hda ⊢
              rw [Nat.add_assoc, Nat.add_comm (ν p.1 p.2) (Multi.rest ps ν p.2)]
              exact hda
            · have ha' : ¬ (a : ℕ) = (p.1 : ℕ) := fun e => ha (Fin.val_inj.mp e)
              have ha2' : ¬ (a : ℕ) = (p.2 : ℕ) := fun e => ha2 (Fin.val_inj.mp e)
              simp only [ha', ha2', ha, ha2, false_or, ite_false, add_zero] at hda ⊢
              exact hda
        obtain ⟨c', hc', hacc⟩ :=
          ih _ (Cnt.tl cs) _ o hlen' hct hstep ν h6 hsym hloop hdx h2 hne' hmir' hd7
        refine ⟨c', hc', ?_⟩
        rw [Cnt.packPairs_cons]
        exact (Nat.add_assoc acc _ _).symm.trans hacc

end Erdos151
