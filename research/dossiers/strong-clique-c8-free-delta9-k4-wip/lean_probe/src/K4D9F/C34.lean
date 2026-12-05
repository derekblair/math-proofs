module

public import K4D9F.MainC
public import K4D9R.Job
public import K4D9Q.Lv
public import K4D9Q.D.L8s
public import K4D9Q.D.L5
public import K4D9Q.D.L7
public import K4D9Q.D.L9a
public import K4D9Q.Sound
import K4D9F.Cell50
import K4D9P.Cell43.Setup
import K4D9P.Cell43.Count
import K4D9R.Setup
import K4D9R.Comp
import K4D9R.Count
import K4D9R.Glue2
import K4D9R.Cls3
import K4D9R.Cores
import K4D9Q.P8
import K4D9Q.P8b
import K4D9Q.Glue
import K4D9Q.Post
import K4D9R.D.F533.Q0

/-!
K4D9F.C34 — the (3,4) open cell (from the survivor-family facts) at Δ = 9 (native, Neon review pending). A violation (|C| ≥ 43) has E ≤ hD 4 = 23 edges
avoiding U and, after relabelling U to a pattern rep F = REPS3[r], Σ n_x ≥ 40 + r − E (`acct3`) with n_x ≤ capU, so
E ≥ 16. By `comp_shape4` the non-isolated vertices W of H − U number 7..9 or split as 7 + 3, 5 + 5 (separated) or
K5 + K3 + K3. The C-graph on each labelled block is classified by min-degree deletion (`K4D9Q.lv*`, post-checks P8/P8b):
a listed QH core gives C-degree ≤ A (A = 6 for E ≤ 21, A = 5 otherwise) outside it, so Σ n_x ≤ 3A < 40 + r − E;
otherwise the block graph is a listed survivor class whose K4D9U3 jobs (`ClassDone`, families F7s/F8s/F9a/F73/F55/F533)
refute the configuration.
-/

@[expose] public section
namespace K4D9F
open SimpleGraph KGen K4D10F K4D10M K4D9C3 K4D9U3 K4D9Q K4D9Q.D K4D9R
open K4D9P.Cell43 (label sc_of free_of Wset wset_cover wset_notU avoid_le_choose)

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

private def blk3 (a : Nat) : Nat := if a < 5 then 0 else if a < 8 then 1 else 2

private theorem k533_adj : ∀ a < 11, ∀ b < 11, adjR K4D9R.D.F533.Q0.K533 a b = (a != b && blk3 a == blk3 b) := by
  decide +kernel

/-- the (3,4) cell from the survivor-family facts (instantiated in K4D9F.C34fin by K4D9R.Fam.*) -/
theorem openCell9_34_of
    (hF7s : ∀ j < L7.length, 16 ≤ ec (adjR (L7.getD j [])) 7 → ClassDone.{u} 7 (adjR (L7.getD j [])))
    (hF8s : ∀ j < L8s.length, ClassDone.{u} 8 (adjR (L8s.getD j [])))
    (hF9a : ∀ j < L9a.length, ClassDone.{u} 9 (adjR (L9a.getD j [])))
    (hF73 : ∀ i < L7.length, ∀ j < 4, 16 ≤ ec (adjS 7 (L7.getD i []) (L3all.getD j [])) 10 →
      ec (adjS 7 (L7.getD i []) (L3all.getD j [])) 10 ≤ 23 → ClassDone.{u} 10 (adjS 7 (L7.getD i []) (L3all.getD j [])))
    (hF55 : ∀ i < L5.length, ∀ j < L5.length, 16 ≤ ec (adjS 5 (L5.getD i []) (L5.getD j [])) 10 →
      ClassDone.{u} 10 (adjS 5 (L5.getD i []) (L5.getD j [])))
    (G : SimpleGraph V) [DecidableRel G.Adj] (hC8 : IsC2kFree G 4) (C : Finset (Sym2 V))
    (hC : CCKP43M.IsStrongCliqueSet G C) (hdeg : ∀ v, G.degree v ≤ 9) : OpenCell9 G C hC 3 4 := by
  intro U hU hT hsp _
  by_contra hgt
  push Not at hgt
  let _ : DecidableRel (edgeInducedGraph G C hC.1).Adj := Classical.decRel _
  have hloop : ∀ v, s(v, v) ∉ C := fun v h => G.loopless.irrefl _ (hC.1 _ h)
  have hsc := sc_of G C hC
  have hfree := free_of G hC8
  have hadj : ∀ x y, (edgeInducedGraph G C hC.1).Adj x y ↔ s(x, y) ∈ C := fun _ _ => Iff.rfl
  have hh : ∀ (e : Nat → V) (a b : Nat), hOf (edgeInducedGraph G C hC.1) e a b = true ↔ s(e a, e b) ∈ C :=
    fun e a b => by simp only [hOf, decide_eq_true_eq]; exact Iff.rfl
  set E := (C.filter fun e => ∀ v ∈ e, v ∉ U).card with hEdef
  have hE23 : E ≤ 23 := by
    have := avoid_hD G hC8 C hC U 4 hT (by norm_num) hsp
    have h4 : hD 4 = 23 := by decide
    omega
  -- U, its pattern, and the U-free job hypothesis
  obtain ⟨uu, uinj, uU, Uu⟩ := label U 3 hU (by decide)
  have hacct := acct3 G C hC.1 U uu uU Uu
  rw [← hEdef] at hacct
  have hF3 := Fof3_le (pat3 G uu)
  obtain ⟨r, hr, s, hs, hlen, hFiso⟩ := pattern_rep3 G uu
  obtain ⟨hslt, hsinj⟩ := S3_ok s hs
  have H0 : HypJ G (edgeInducedGraph G C hC.1) uu uu 0 [] (Fof3 (pat3 G uu))
      (40 + (Fof3 (pat3 G uu)).length - E) :=
    ⟨hsc, hfree, hdeg, uinj, fun a ha => absurd ha (Nat.not_lt_zero a), fun _ _ a ha => absurd ha (Nat.not_lt_zero a),
      gU_of3 G uu, fun a ha => absurd ha (Nat.not_lt_zero a), fun p hp => by simp at hp, Fdeg_of3 G uu, by omega⟩
  have hrl := REPS3_len r hr
  have H1 := HypJ.relabelU3 H0 (fun x => s.getD x 0) hslt hsinj (REPS3.getD r []) hFiso (REPS3_Fdeg r hr)
    (40 + r - E) (by omega)
  have hcs : capU (REPS3.getD r []) 0 + capU (REPS3.getD r []) 1 + capU (REPS3.getD r []) 2 = 21 + 2 * r := by
    rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) with rfl | rfl | rfl | rfl <;> decide
  have hE16 : 16 ≤ E := by
    have := H1.big; have := H1.ncap 0 (by omega); have := H1.ncap 1 (by omega); have := H1.ncap 2 (by omega)
    omega
  have uU' : ∀ x < 3, uu (s.getD x 0) ∈ U := fun x hx => uU _ (hslt x hx)
  -- the two closers
  have closeDeg : ∀ (e : Nat → V) (q A : Nat), 3 * A < 40 + r - E → (∀ a < q, e a ∉ U) →
      (∀ x, (∀ a < q, x ≠ e a) → ((edgeInducedGraph G C hC.1).neighborFinset x).card ≤ A) → False :=
    fun e q A hA heU hd => close_by_deg H1 hA (fun x hx a ha h => heU a ha (by rw [← h]; exact uU' x hx)) hd
  have closeCls : ∀ (e : Nat → V) (q : Nat) (adj : Nat → Nat → Bool) (σ : Nat → Nat), ClassDone.{u} q adj →
      Bij σ q → (∀ a < q, ∀ b < q, e a = e b → a = b) → (∀ a < q, e a ∉ U) →
      (∀ a < q, ∀ b < q, adj a b = hOf (edgeInducedGraph G C hC.1) e (σ a) (σ b)) → ec adj q = E → False :=
    fun e q adj σ hD hσ einj heU hiso hE =>
      close_by_class H1 hr rfl rfl hD hσ einj (fun x hx a ha h => heU a ha (by rw [← h]; exact uU' x hx)) hiso hE
  have hcount : ∀ (e : Nat → V) (q : Nat), (∀ a < q, ∀ b < q, e a = e b → a = b) → (∀ a < q, e a ∉ U) →
      (∀ v ∈ Wset C U, ∃ a < q, e a = v) → E = ec (hOf (edgeInducedGraph G C hC.1) e) q :=
    fun e q einj heU hW => avoid_eq_ec C U hloop e q einj (fun v w h hv hw => hW v (wset_cover C U v w h hv hw))
      heU _ (hh e)
  have ecIso : ∀ (e : Nat → V) (q : Nat) (adj : Nat → Nat → Bool) (σ : Nat → Nat), Bij σ q →
      (∀ a < q, ∀ b < q, adj a b = hOf (edgeInducedGraph G C hC.1) e (σ a) (σ b)) →
      ec adj q = ec (hOf (edgeInducedGraph G C hC.1) e) q :=
    fun e q adj σ hσ hiso => (ec_congr _ _ q hiso).trans (ec_rl _ hσ (hOf_sym e q))
  have classify : ∀ (e : Nat → V) (q : Nat) (cores : List Core) (L : List (List Nat)) (A : Nat),
      (∀ a < q, ∀ b < q, e a = e b → a = b) → (∀ a < q, e a ∉ U) → 3 * A < 40 + r - E →
      (∀ c < cores.length, ∃ pw Lf, K4D9P.qhCert (cores.getD c (0, [])).1 (cores.getD c (0, [])).2 pw Lf A = true) →
      (∀ c < cores.length, ∀ p ∈ (cores.getD c (0, [])).2,
        p.1 < (cores.getD c (0, [])).1 ∧ p.2 < (cores.getD c (0, [])).1) →
      Good q cores L false (hOf (edgeInducedGraph G C hC.1) e) →
      ∃ j < L.length, ∃ σ : Nat → Nat, Bij σ q ∧
        ∀ a < q, ∀ b < q, adjR (L.getD j []) a b = hOf (edgeInducedGraph G C hC.1) e (σ a) (σ b) := by
    intro e q cores L A einj heU hA hc hl hg
    rcases good_close hsc hfree e einj hc hl hg with hd | h
    · exact (closeDeg e q A hA heU hd).elim
    · exact h
  rcases comp_shape4 G C hC.1 U hT (by have h : 16 ≤ E := hE16; rw [hEdef] at h; convert h using 3) with hW | ⟨A, B, hA, hB, hsep, hWAB⟩ |
      ⟨A, B, hA, hB, hsep, hWAB⟩ | ⟨A, B, B', hA, hB, hB', s1, s2, s3, c1, c2, c3, hW⟩
  · -- one labelled set W, 7 ≤ |W| ≤ 9
    have hc := avoid_le_choose C U hloop
    rw [← hEdef] at hc
    have h7 : 7 ≤ (Wset C U).card := by
      by_contra hlt
      push Not at hlt
      have := Nat.choose_le_choose 2 (show (Wset C U).card ≤ 6 by omega)
      have h62 : Nat.choose 6 2 = 15 := by decide
      omega
    obtain ⟨q, hq⟩ : ∃ q, (Wset C U).card = q := ⟨_, rfl⟩
    obtain ⟨e, einj, eW, We⟩ := label (Wset C U) q hq (by omega)
    have heU : ∀ a < q, e a ∉ U := fun a ha => wset_notU C U (eW a ha)
    have hE := hcount e q einj heU We
    have hsy := hOf_sym (C := edgeInducedGraph G C hC.1) e q
    have hir := hOf_irr (C := edgeInducedGraph G C hC.1) e q
    rcases (by omega : q = 7 ∨ q = 8 ∨ q = 9) with rfl | rfl | rfl
    · obtain ⟨j, hj, σ, hσ, hiso⟩ := classify e 7 C5 L7 5 einj heU (by omega) certC5 ltC5
        (lv7 _ hsy hir (by omega) (by omega))
      have := ecIso e 7 _ σ hσ hiso
      exact closeCls e 7 _ σ (hF7s j hj (by omega)) hσ einj heU hiso (by omega)
    · by_cases hE21 : E ≤ 21
      · have g := post_step (lo := 16) (hi := 21) (by omega) hsy (lv8' _ hsy hir (by omega) (by omega)) (le_refl _)
          (fun _ _ => rfl) (by omega) (by omega) K4D9Q.P8.hchk
        obtain ⟨j, hj, σ, hσ, hiso⟩ := classify e 8 C56 L8s 6 einj heU (by omega) certC56 ltC56 g
        have := ecIso e 8 _ σ hσ hiso
        exact closeCls e 8 _ σ (hF8s j hj) hσ einj heU hiso (by omega)
      · have g := post_step (lo := 22) (hi := 23) (by omega) hsy (lv8 _ hsy hir (by omega) (by omega)) (le_refl _)
          (fun _ _ => rfl) (by omega) (by omega) K4D9Q.P8b.hchk
        obtain ⟨j, hj, -⟩ := classify e 8 C5 [] 5 einj heU (by omega) certC5 ltC5 g
        simp at hj
    · by_cases hE21 : E ≤ 21
      · obtain ⟨j, hj, σ, hσ, hiso⟩ := classify e 9 C56 L9a 6 einj heU (by omega) certC56 ltC56
          (lv9a _ hsy hir (by omega) (by omega))
        have := ecIso e 9 _ σ hσ hiso
        exact closeCls e 9 _ σ (hF9a j hj) hσ einj heU hiso (by omega)
      · obtain ⟨j, hj, -⟩ := classify e 9 C5 [] 5 einj heU (by omega) certC5 ltC5
          (lv9b _ hsy hir (by omega) (by omega))
        simp at hj
  · -- 7 + 3
    obtain ⟨eA, injA, eAin, AeA⟩ := label A 7 hA (by decide)
    obtain ⟨eB, injB, eBin, BeB⟩ := label B 3 hB (by decide)
    have einj : ∀ a < 10, ∀ b < 10, cat2 7 eA eB a = cat2 7 eA eB b → a = b :=
      cat2_inj C U A B hsep eAin eBin injA injB
    have heU : ∀ a < 10, cat2 7 eA eB a ∉ U := cat2_notU C U A B hsep eAin eBin
    have hE := hcount (cat2 7 eA eB) 10 einj heU fun v hv => cat2_cover A B AeA BeB v
      (by have h := hWAB hv; simp only [Finset.mem_union] at h ⊢; exact h)
    have hsp2 : ec (hOf (edgeInducedGraph G C hC.1) (cat2 7 eA eB)) 10 = ec (hOf (edgeInducedGraph G C hC.1) eA) 7 + ec (hOf (edgeInducedGraph G C hC.1) eB) 3 :=
      cat2_ec C U A B _ hadj hsep eAin eBin
    have hB3 := ec_le (hOf (edgeInducedGraph G C hC.1) eB) 3
    have ht3 : tri 3 = 3 := rfl
    obtain ⟨i, hi7, σA, hσA, hisoA⟩ := classify eA 7 C5 L7 5 injA (fun a ha => hsep.1 _ (eAin a ha)) (by omega)
      certC5 ltC5 (lv7 _ (hOf_sym eA 7) (hOf_irr eA 7) (by omega) (by omega))
    obtain ⟨j, hj, σB, hσB, hisoB⟩ := cls3 _ (hOf_sym (C := (edgeInducedGraph G C hC.1)) eB 3) (hOf_irr (C := (edgeInducedGraph G C hC.1)) eB 3)
    have hiso : ∀ a < 10, ∀ b < 10, adjS 7 (L7.getD i []) (L3all.getD j []) a b =
        hOf (edgeInducedGraph G C hC.1) (cat2 7 eA eB) (sig2 7 σA σB a) (sig2 7 σA σB b) :=
      iso2 C U A B _ hadj hsep eAin eBin hσA hσB hisoA hisoB
    have hσ : Bij (sig2 7 σA σB) 10 := sig2_bij hσA hσB
    have := ecIso _ 10 _ _ hσ hiso
    exact closeCls _ 10 _ _ (hF73 i hi7 j hj (by omega) (by omega)) hσ einj heU hiso (by omega)
  · -- 5 + 5
    obtain ⟨eA, injA, eAin, AeA⟩ := label A 5 hA (by decide)
    obtain ⟨eB, injB, eBin, BeB⟩ := label B 5 hB (by decide)
    have einj : ∀ a < 10, ∀ b < 10, cat2 5 eA eB a = cat2 5 eA eB b → a = b :=
      cat2_inj C U A B hsep eAin eBin injA injB
    have heU : ∀ a < 10, cat2 5 eA eB a ∉ U := cat2_notU C U A B hsep eAin eBin
    have hE := hcount (cat2 5 eA eB) 10 einj heU fun v hv => cat2_cover A B AeA BeB v
      (by have h := hWAB hv; simp only [Finset.mem_union] at h ⊢; exact h)
    have hsp2 : ec (hOf (edgeInducedGraph G C hC.1) (cat2 5 eA eB)) 10 = ec (hOf (edgeInducedGraph G C hC.1) eA) 5 + ec (hOf (edgeInducedGraph G C hC.1) eB) 5 :=
      cat2_ec C U A B _ hadj hsep eAin eBin
    have hA5 := ec_le (hOf (edgeInducedGraph G C hC.1) eA) 5
    have hB5 := ec_le (hOf (edgeInducedGraph G C hC.1) eB) 5
    have ht5 : tri 5 = 10 := rfl
    obtain ⟨i, hi5, σA, hσA, hisoA⟩ := classify eA 5 C5 L5 5 injA (fun a ha => hsep.1 _ (eAin a ha)) (by omega)
      certC5 ltC5 (lv5 _ (hOf_sym eA 5) (hOf_irr eA 5) (by omega) (by omega))
    obtain ⟨j, hj5, σB, hσB, hisoB⟩ := classify eB 5 C5 L5 5 injB (fun a ha => hsep.2.1 _ (eBin a ha)) (by omega)
      certC5 ltC5 (lv5 _ (hOf_sym eB 5) (hOf_irr eB 5) (by omega) (by omega))
    have hiso : ∀ a < 10, ∀ b < 10, adjS 5 (L5.getD i []) (L5.getD j []) a b =
        hOf (edgeInducedGraph G C hC.1) (cat2 5 eA eB) (sig2 5 σA σB a) (sig2 5 σA σB b) :=
      iso2 C U A B _ hadj hsep eAin eBin hσA hσB hisoA hisoB
    have hσ : Bij (sig2 5 σA σB) 10 := sig2_bij hσA hσB
    have := ecIso _ 10 _ _ hσ hiso
    exact closeCls _ 10 _ _ (hF55 i hi5 j hj5 (by omega)) hσ einj heU hiso (by omega)
  · -- K5 + K3 + K3
    obtain ⟨eA, injA, eAin, AeA⟩ := label A 5 hA (by decide)
    obtain ⟨eB, injB, eBin, BeB⟩ := label B 3 hB (by decide)
    obtain ⟨eB', injB', eBin', BeB'⟩ := label B' 3 hB' (by decide)
    have injR := cat2_inj C U B B' s3 eBin eBin' injB injB'
    have eRin := cat2_mem eBin eBin'
    have sAR := s1.union s2
    let e := cat2 5 eA (cat2 3 eB eB')
    have einj : ∀ a < 11, ∀ b < 11, e a = e b → a = b := cat2_inj C U A (B ∪ B') sAR eAin eRin injA injR
    have heU : ∀ a < 11, e a ∉ U := cat2_notU C U A (B ∪ B') sAR eAin eRin
    have hcov : ∀ v ∈ Wset C U, ∃ a < 11, e a = v := by
      intro v hv
      have hv' : v ∈ A ∪ (B ∪ B') := by
        have h := hW hv
        simp only [Finset.mem_union] at h ⊢
        rcases h with (h | h) | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      obtain ⟨a, ha, hae⟩ := cat2_cover A (B ∪ B') AeA (cat2_cover B B' BeB BeB') v hv'
      exact ⟨a, by omega, hae⟩
    have hE := hcount e 11 einj heU hcov
    have hmem : ∀ a < 11, (blk3 a = 0 → e a ∈ A) ∧ (blk3 a = 1 → e a ∈ B) ∧ (blk3 a = 2 → e a ∈ B') := by
      intro a ha
      by_cases h5 : a < 5
      · have hb : blk3 a = 0 := by simp [blk3, h5]
        refine ⟨fun _ => ?_, fun h => by omega, fun h => by omega⟩
        show cat2 5 eA (cat2 3 eB eB') a ∈ A
        rw [cat2_lt h5]; exact eAin a h5
      · by_cases h8 : a < 8
        · have hb : blk3 a = 1 := by simp [blk3, h5, h8]
          refine ⟨fun h => by omega, fun _ => ?_, fun h => by omega⟩
          show cat2 5 eA (cat2 3 eB eB') a ∈ B
          rw [cat2_ge (show 5 ≤ a by omega), cat2_lt (show a - 5 < 3 by omega)]; exact eBin _ (by omega)
        · have hb : blk3 a = 2 := by simp [blk3, h5, h8]
          refine ⟨fun h => by omega, fun h => by omega, fun _ => ?_⟩
          show cat2 5 eA (cat2 3 eB eB') a ∈ B'
          rw [cat2_ge (show 5 ≤ a by omega), cat2_ge (show 3 ≤ a - 5 by omega)]; exact eBin' _ (by omega)
    have hb3 : ∀ a, blk3 a = 0 ∨ blk3 a = 1 ∨ blk3 a = 2 := by
      intro a
      by_cases h5 : a < 5
      · simp [blk3, h5]
      · by_cases h8 : a < 8 <;> simp [blk3, h5, h8]
    have hiso : ∀ a < 11, ∀ b < 11, adjR K4D9R.D.F533.Q0.K533 a b = hOf (edgeInducedGraph G C hC.1) e ((fun x => x) a) ((fun x => x) b) := by
      intro a ha b hb
      show adjR K4D9R.D.F533.Q0.K533 a b = hOf (edgeInducedGraph G C hC.1) e a b
      rw [k533_adj a ha b hb]
      by_cases hab : a = b
      · subst hab
        simp [hOf]
      have hne : e a ≠ e b := fun h => hab (einj a ha b hb h)
      obtain ⟨ma0, ma1, ma2⟩ := hmem a ha
      obtain ⟨mb0, mb1, mb2⟩ := hmem b hb
      have hab' : (a != b) = true := by simpa using hab
      rw [hab', Bool.true_and]
      by_cases hk : blk3 a = blk3 b
      · rw [show (blk3 a == blk3 b) = true by simpa using hk]
        symm
        refine (hh e a b).2 ?_
        rcases hb3 a with h0 | h0 | h0
        · exact c1 _ (ma0 h0) _ (mb0 (hk ▸ h0)) hne
        · exact c2 _ (ma1 h0) _ (mb1 (hk ▸ h0)) hne
        · exact c3 _ (ma2 h0) _ (mb2 (hk ▸ h0)) hne
      · rw [show (blk3 a == blk3 b) = false by simpa using hk]
        symm
        simp only [hOf, decide_eq_false_iff_not]
        rw [hadj]
        rcases hb3 a with h0 | h0 | h0 <;> rcases hb3 b with h1 | h1 | h1 <;>
          first
          | omega
          | exact s1.2.2.2 _ (ma0 h0) _ (mb1 h1)
          | exact s2.2.2.2 _ (ma0 h0) _ (mb2 h1)
          | exact s3.2.2.2 _ (ma1 h0) _ (mb2 h1)
          | exact s1.symm.2.2.2 _ (ma1 h0) _ (mb0 h1)
          | exact s2.symm.2.2.2 _ (ma2 h0) _ (mb0 h1)
          | exact s3.symm.2.2.2 _ (ma2 h0) _ (mb1 h1)
    have hid : Bij (fun x => x) 11 := ⟨fun a ha => ha, fun a _ b _ h => h⟩
    have := ecIso e 11 _ _ hid hiso
    exact closeCls e 11 _ (fun x => x) K4D9R.D.F533.Q0.done hid einj heU hiso (by omega)

end K4D9F
end
