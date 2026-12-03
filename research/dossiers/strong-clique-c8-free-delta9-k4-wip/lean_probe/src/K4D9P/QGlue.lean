module

public import K4D9P.Box
public import K4D9P.QDefs
public import Mathlib.Data.Fin.Tuple.Sort

/-!
K4D9P.QGlue — from a labelled 7-vertex Q to the Q-list tree (bridge item B4, LEAN_PLAN rev 17; Δ = 9 port of K4D10G.QGlue for phase B1; native, Neon review
pending). Mathlib.
`qmOf C e` is the 21-bit C[Q]-mask over `prs`, `cqOf qm` its edge list; `cQ_qmOf`: C.Adj (e a) (e b) ↔ adjQ (cqOf (qmOf C e)) a b.
`Cres C e q cqc`: C with the Q-edges outside cqc removed; `HypJ.restrict`: a HypJ for cq gives one for any sub-edge-list
cqc (strong cliques are closed under subsets, and n_x is unchanged because removed edges lie inside Q).
-/

@[expose] public section
namespace K4D9P
open SimpleGraph K4D9C K4D10M Finset

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G C : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel C.Adj] {uu e : Nat → V} {q : Nat}
  {cq F : List (Nat × Nat)} {m : List Nat}

def qmOf (C : SimpleGraph V) [DecidableRel C.Adj] (e : Nat → V) : Nat :=
  maskOf 21 fun p => decide (C.Adj (e (pr p).1) (e (pr p).2))

omit [Fintype V] [DecidableEq V] in
theorem prs_lt : ∀ p < 21, (pr p).1 < (pr p).2 ∧ (pr p).2 < 7 := by decide

omit [Fintype V] [DecidableEq V] in
theorem prs_cover : ∀ a < 7, ∀ b < 7, a < b → ∃ p < 21, pr p = (a, b) := by decide

omit [Fintype V] [DecidableEq V] in
theorem mem_cqOf {qm : Nat} {x : Nat × Nat} : x ∈ cqOf qm ↔ ∃ p < 21, mem qm p = true ∧ pr p = x := by
  unfold cqOf
  simp only [List.mem_filterMap, List.mem_range]
  constructor
  · rintro ⟨p, hp, h⟩
    by_cases hm : mem qm p = true
    · rw [if_pos hm] at h; exact ⟨p, hp, hm, Option.some.inj h⟩
    · rw [if_neg hm] at h; exact absurd h (by simp)
  · rintro ⟨p, hp, hm, rfl⟩
    exact ⟨p, hp, by rw [if_pos hm]⟩

omit [Fintype V] [DecidableEq V] in
theorem adjQ_iff (L : List (Nat × Nat)) (a b : Nat) : adjQ L a b = true ↔ (a, b) ∈ L ∨ (b, a) ∈ L := by
  unfold adjQ
  rw [List.any_eq_true]
  constructor
  · rintro ⟨⟨x, y⟩, hx, h⟩
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl hx
    · exact Or.inr hx
  · rintro (h | h)
    · exact ⟨_, h, by simp⟩
    · exact ⟨_, h, by simp⟩

omit [Fintype V] [DecidableEq V] in
theorem adjQ_comm (L : List (Nat × Nat)) (a b : Nat) : adjQ L a b = adjQ L b a := by
  apply Bool.eq_iff_iff.2
  rw [adjQ_iff, adjQ_iff]; exact Or.comm

omit [Fintype V] in
theorem mem_qmOf (p : Nat) : mem (qmOf C e) p = true ↔ p < 21 ∧ C.Adj (e (pr p).1) (e (pr p).2) := by
  rw [mem_iff_testBit, qmOf, testBit_maskOf_iff]
  simp

omit [Fintype V] in
theorem cQ_qmOf (a b : Nat) (ha : a < 7) (hb : b < 7) : C.Adj (e a) (e b) ↔ adjQ (cqOf (qmOf C e)) a b = true := by
  rw [adjQ_iff, mem_cqOf, mem_cqOf]
  constructor
  · intro h
    rcases Nat.lt_trichotomy a b with hab | rfl | hab
    · obtain ⟨p, hp, hpr⟩ := prs_cover a ha b hb hab
      exact Or.inl ⟨p, hp, (mem_qmOf p).2 ⟨hp, by rw [hpr]; exact h⟩, hpr⟩
    · exact absurd h (C.loopless.irrefl _)
    · obtain ⟨p, hp, hpr⟩ := prs_cover b hb a ha hab
      exact Or.inr ⟨p, hp, (mem_qmOf p).2 ⟨hp, by rw [hpr]; exact h.symm⟩, hpr⟩
  · rintro (⟨p, hp, hm, hpr⟩ | ⟨p, hp, hm, hpr⟩)
    · have := ((mem_qmOf p).1 hm).2; rw [hpr] at this; exact this
    · have := ((mem_qmOf p).1 hm).2; rw [hpr] at this; exact this.symm

omit [Fintype V] [DecidableEq V] in
theorem cqOf_lt (qm : Nat) : ∀ x ∈ cqOf qm, x.1 < 7 ∧ x.2 < 7 := by
  intro x hx
  obtain ⟨p, hp, _, rfl⟩ := mem_cqOf.1 hx
  have := prs_lt p hp
  omega

omit [Fintype V] [DecidableEq V] in
theorem adjQ_cqOf_sub {c qm : Nat} (h : (c &&& qm) = c) (a b : Nat) :
    adjQ (cqOf c) a b = true → adjQ (cqOf qm) a b = true := by
  rw [adjQ_iff, adjQ_iff, mem_cqOf, mem_cqOf, mem_cqOf, mem_cqOf]
  have hs : ∀ p, mem c p = true → mem qm p = true := by
    intro p hp
    rw [mem_iff_testBit] at hp ⊢
    have := congrArg (fun x => x.testBit p) h
    simp only [Nat.testBit_and, hp, Bool.true_and] at this
    exact this
  rintro (⟨p, hp, hm, hpr⟩ | ⟨p, hp, hm, hpr⟩)
  · exact Or.inl ⟨p, hp, hs p hm, hpr⟩
  · exact Or.inr ⟨p, hp, hs p hm, hpr⟩

/-- C with the Q-edges outside cqc removed -/
def Cres (C : SimpleGraph V) (e : Nat → V) (q : Nat) (cqc : List (Nat × Nat)) : SimpleGraph V where
  Adj x y := C.Adj x y ∧ ((∃ a < q, e a = x) → (∃ b < q, e b = y) →
    ∃ a < q, ∃ b < q, e a = x ∧ e b = y ∧ adjQ cqc a b = true)
  symm := ⟨fun x y ⟨h, hr⟩ => ⟨h.symm, fun hy hx => by
    obtain ⟨a, ha, b, hb, rfl, rfl, hab⟩ := hr hx hy
    exact ⟨b, hb, a, ha, rfl, rfl, by rw [adjQ_comm]; exact hab⟩⟩⟩
  loopless := ⟨fun x h => C.loopless.irrefl x h.1⟩

theorem HypJ.restrict {need : Nat} (H : HypJ G C uu e q cq F need) {cqc : List (Nat × Nat)}
    (hsub : ∀ a < q, ∀ b < q, adjQ cqc a b = true → adjQ cq a b = true) (hlt : ∀ p ∈ cqc, p.1 < q ∧ p.2 < q) :
    @HypJ V _ _ G (Cres C e q cqc) _ (Classical.decRel _) uu e q cqc F need := by
  classical
  have hn : ∀ x < 4, nC (Cres C e q cqc) uu x = nC C uu x := by
    intro x hx
    unfold nC
    congr 1
    ext y
    simp only [mem_sdiff, mem_neighborFinset]
    constructor
    · rintro ⟨h, hy⟩; exact ⟨h.1, hy⟩
    · rintro ⟨h, hy⟩
      refine ⟨⟨h, fun ⟨a, ha, hax⟩ => absurd hax.symm (H.ue x hx a ha)⟩, hy⟩
  refine ⟨⟨fun x y h => H.sc.1 h.1, fun a b c d h1 h2 => H.sc.2 a b c d h1.1 h2.1⟩, H.free, H.deg, H.uinj, H.einj, H.ue,
    H.gU, ?_, hlt, H.Fdeg, ?_⟩
  · intro a ha b hb
    constructor
    · rintro ⟨_, hr⟩
      obtain ⟨a', ha', b', hb', h1, h2, hab⟩ := hr ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
      rw [H.einj a' ha' a ha h1, H.einj b' hb' b hb h2] at hab
      exact hab
    · intro hab
      exact ⟨(H.cQ a ha b hb).2 (hsub a ha b hb hab), fun _ _ => ⟨a, ha, b, hb, rfl, rfl, hab⟩⟩
  · have := H.big
    rw [hn 0 (by omega), hn 1 (by omega), hn 2 (by omega), hn 3 (by omega)]
    convert this using 1

/-- relabel Q by τ: a HypJ for cq gives one for any L with adjQ L a b = adjQ cq (τ a) (τ b) -/
theorem HypJ.relabel {need : Nat} (H : HypJ G C uu e q cq F need) (τ : Nat → Nat) (hτ : ∀ a < q, τ a < q)
    (hinj : ∀ a < q, ∀ b < q, τ a = τ b → a = b) (L : List (Nat × Nat))
    (hL : ∀ a < q, ∀ b < q, adjQ L a b = adjQ cq (τ a) (τ b)) (hLlt : ∀ p ∈ L, p.1 < q ∧ p.2 < q) :
    HypJ G C uu (fun a => e (τ a)) q L F need :=
  ⟨H.sc, H.free, H.deg, H.uinj, fun a ha b hb h => hinj a ha b hb (H.einj _ (hτ a ha) _ (hτ b hb) h),
    fun x hx a ha => H.ue x hx _ (hτ a ha), H.gU,
    fun a ha b hb => by rw [hL a ha b hb]; exact H.cQ _ (hτ a ha) _ (hτ b hb), hLlt, H.Fdeg, H.big⟩

omit [Fintype V] [DecidableEq V] in
theorem cntR_sum (f : Nat → Bool) : ∀ n, cntR f n = ∑ p ∈ Finset.range n, if f p = true then 1 else 0
  | 0 => rfl
  | n + 1 => by rw [Finset.sum_range_succ, ← cntR_sum f n]; rfl

omit [Fintype V] [DecidableEq V] in
theorem incid_two : ∀ p < 21, (∑ i ∈ Finset.range 7, if incid p i = true then 1 else 0) = 2 := by decide

omit [Fintype V] [DecidableEq V] in
/-- handshake on masks -/
theorem handshake (qm : Nat) : 2 * popc 21 qm = ∑ i ∈ Finset.range 7, degM qm i := by
  unfold degM
  simp only [cntR_sum, popc_cntR]
  rw [Finset.sum_comm, Nat.two_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  have h2 := incid_two p (Finset.mem_range.1 hp)
  cases hm : mem qm p
  · simp
  · simp only [Bool.true_and, if_true]
    omega

def other (p i : Nat) : Nat := if (pr p).1 = i then (pr p).2 else (pr p).1

def pidx (i j : Nat) : Nat := prs.findIdx fun x => x == (min i j, max i j)

omit [Fintype V] [DecidableEq V] in
theorem pidx_F1 : ∀ i < 7, ∀ p < 21, incid p i = true → other p i < 7 ∧ other p i ≠ i ∧ pidx i (other p i) = p := by
  decide

omit [Fintype V] [DecidableEq V] in
theorem pidx_F2 : ∀ i < 7, ∀ j < 7, j ≠ i → pidx i j < 21 ∧ incid (pidx i j) i = true ∧ other (pidx i j) i = j ∧
    (pr (pidx i j) = (i, j) ∨ pr (pidx i j) = (j, i)) := by
  decide

def dQ (C : SimpleGraph V) [DecidableRel C.Adj] (e : Nat → V) (i : Nat) : Nat :=
  ((Finset.range 7).filter fun j => C.Adj (e i) (e j)).card

omit [Fintype V] in
theorem degM_qmOf (i : Nat) (hi : i < 7) : degM (qmOf C e) i = dQ C e i := by
  unfold degM dQ
  rw [cntR_sum, ← Finset.card_filter]
  apply Finset.card_nbij' (fun p => other p i) (fun j => pidx i j)
  · intro p hp
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq, Bool.and_eq_true] at hp ⊢
    obtain ⟨hp21, hm, hinc⟩ := hp
    obtain ⟨h1, h2, h3⟩ := pidx_F1 i hi p hp21 hinc
    refine ⟨h1, ?_⟩
    have hadj := ((mem_qmOf p).1 hm).2
    obtain ⟨_, _, _, h4⟩ := pidx_F2 i hi _ h1 h2
    rw [h3] at h4
    rcases h4 with h4 | h4 <;> rw [h4] at hadj
    · exact hadj
    · exact hadj.symm
  · intro j hj
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq, Bool.and_eq_true] at hj ⊢
    obtain ⟨hj7, hadj⟩ := hj
    have hji : j ≠ i := fun h => by subst h; exact C.loopless.irrefl _ hadj
    obtain ⟨h1, h2, _, h4⟩ := pidx_F2 i hi j hj7 hji
    refine ⟨h1, (mem_qmOf _).2 ⟨h1, ?_⟩, h2⟩
    rcases h4 with h4 | h4 <;> rw [h4]
    · exact hadj
    · exact hadj.symm
  · intro p hp
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq, Bool.and_eq_true] at hp
    exact (pidx_F1 i hi p hp.1 hp.2.2).2.2
  · intro j hj
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hj
    have hji : j ≠ i := fun h => by subst h; exact C.loopless.irrefl _ hj.2
    exact (pidx_F2 i hi j hj.1 hji).2.2.1

/-- the Q-part of HypJ for a relabelling e ∘ τ, with cq read off the graph -/
theorem HypJ.reQ {need : Nat} (H : HypJ G C uu e 7 cq F need) (τ : Nat → Nat) (hτ : ∀ a < 7, τ a < 7)
    (hinj : ∀ a < 7, ∀ b < 7, τ a = τ b → a = b) :
    HypJ G C uu (fun a => e (τ a)) 7 (cqOf (qmOf C fun a => e (τ a))) F need :=
  ⟨H.sc, H.free, H.deg, H.uinj, fun a ha b hb h => hinj a ha b hb (H.einj _ (hτ a ha) _ (hτ b hb) h),
    fun x hx a ha => H.ue x hx _ (hτ a ha), H.gU, fun a ha b hb => cQ_qmOf (e := fun a => e (τ a)) a b ha hb, cqOf_lt _, H.Fdeg, H.big⟩

theorem image_perm7 (τ : Nat → Nat) (hτ : ∀ a < 7, τ a < 7) (hinj : ∀ a < 7, ∀ b < 7, τ a = τ b → a = b) :
    (Finset.range 7).image τ = Finset.range 7 := by
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
    exact Finset.mem_range.2 (hτ a (Finset.mem_range.1 ha))
  · rw [Finset.card_image_of_injOn (fun a ha b hb h => hinj a (Finset.mem_range.1 ha) b (Finset.mem_range.1 hb) h)]

omit [Fintype V] in
theorem dQ_perm (τ : Nat → Nat) (hτ : ∀ a < 7, τ a < 7) (hinj : ∀ a < 7, ∀ b < 7, τ a = τ b → a = b) (i : Nat) :
    dQ C (fun a => e (τ a)) i = dQ C e (τ i) := by
  have himg := image_perm7 τ hτ hinj
  have hio : Set.InjOn τ ((Finset.range 7).filter fun j => C.Adj (e (τ i)) (e (τ j))) := by
    intro a ha b hb h
    exact hinj a (Finset.mem_range.1 (Finset.mem_filter.1 ha).1) b (Finset.mem_range.1 (Finset.mem_filter.1 hb).1) h
  calc dQ C (fun a => e (τ a)) i = ((Finset.range 7).filter fun j => C.Adj (e (τ i)) (e (τ j))).card := rfl
    _ = (((Finset.range 7).filter fun j => C.Adj (e (τ i)) (e (τ j))).image τ).card := (Finset.card_image_of_injOn hio).symm
    _ = (((Finset.range 7).image τ).filter fun k => C.Adj (e (τ i)) (e k)).card := by rw [Finset.filter_image]
    _ = dQ C e (τ i) := by rw [himg]; rfl

omit [Fintype V] in
theorem sum_dQ_perm (τ : Nat → Nat) (hτ : ∀ a < 7, τ a < 7) (hinj : ∀ a < 7, ∀ b < 7, τ a = τ b → a = b) :
    ∑ i ∈ Finset.range 7, dQ C e (τ i) = ∑ i ∈ Finset.range 7, dQ C e i := by
  conv_rhs => rw [← image_perm7 τ hτ hinj]
  rw [Finset.sum_image (fun a ha b hb h => hinj a (Finset.mem_range.1 ha) b (Finset.mem_range.1 hb) h)]

omit [Fintype V] in
theorem popc_qmOf_perm (τ : Nat → Nat) (hτ : ∀ a < 7, τ a < 7) (hinj : ∀ a < 7, ∀ b < 7, τ a = τ b → a = b) :
    popc 21 (qmOf C fun a => e (τ a)) = popc 21 (qmOf C e) := by
  have h1 := handshake (qmOf C fun a => e (τ a))
  have h2 := handshake (qmOf C e)
  rw [Finset.sum_congr rfl fun i hi => degM_qmOf (e := fun a => e (τ a)) i (Finset.mem_range.1 hi)] at h1
  rw [Finset.sum_congr rfl fun i hi => degM_qmOf (e := e) i (Finset.mem_range.1 hi)] at h2
  rw [Finset.sum_congr rfl fun i _ => dQ_perm τ hτ hinj i, sum_dQ_perm τ hτ hinj] at h1
  omega

/-- WLOG nonincreasing C[Q]-degrees -/
theorem exists_sorted (C : SimpleGraph V) [DecidableRel C.Adj] (e : Nat → V) :
    ∃ τ : Nat → Nat, (∀ a < 7, τ a < 7) ∧ (∀ a < 7, ∀ b < 7, τ a = τ b → a = b) ∧
      sortedM (qmOf C fun a => e (τ a)) := by
  let d : Fin 7 → ℕᵒᵈ := fun i => OrderDual.toDual (dQ C e i.val)
  let σ := Tuple.sort d
  have hmono := Tuple.monotone_sort d
  let τ : Nat → Nat := fun a => if h : a < 7 then (σ ⟨a, h⟩).val else a
  have hτ : ∀ a < 7, τ a < 7 := fun a ha => by simp only [τ, dif_pos ha]; exact (σ ⟨a, ha⟩).isLt
  have hinj : ∀ a < 7, ∀ b < 7, τ a = τ b → a = b := fun a ha b hb h => by
    simp only [τ, dif_pos ha, dif_pos hb] at h
    have := σ.injective (Fin.ext h)
    exact congrArg Fin.val this
  refine ⟨τ, hτ, hinj, ?_⟩
  intro i j hij hj
  rw [degM_qmOf i (by omega), degM_qmOf j hj, dQ_perm τ hτ hinj, dQ_perm τ hτ hinj]
  have := hmono (show (⟨i, by omega⟩ : Fin 7) ≤ ⟨j, hj⟩ from Fin.mk_le_mk.2 (Nat.le_of_lt hij))
  simp only [Function.comp, d] at this
  simp only [τ, dif_pos (show i < 7 by omega), dif_pos hj]
  exact OrderDual.toDual_le_toDual.1 this

omit [Fintype V] [DecidableEq V] in
theorem hiso_perm (τ : Nat → Nat) (hτ : ∀ a < 7, τ a < 7) (hinj : ∀ a < 7, ∀ b < 7, τ a = τ b → a = b)
    (hiso : ∀ a < 7, ∃ b < 7, C.Adj (e a) (e b)) : ∀ a < 7, ∃ b < 7, C.Adj (e (τ a)) (e (τ b)) := by
  intro a ha
  obtain ⟨b, hb, h⟩ := hiso (τ a) (hτ a ha)
  have : b ∈ (Finset.range 7).image τ := by rw [image_perm7 τ hτ hinj]; exact Finset.mem_range.2 hb
  obtain ⟨b', hb', rfl⟩ := Finset.mem_image.1 this
  exact ⟨b', Finset.mem_range.1 hb', h⟩

/-- a job with empty residual needs no Q information -/
theorem noQ_close {need : Nat} (H : HypJ G C uu e q cq F need) (hc : classOK F need [] = true) : False :=
  job_core H (uu 0) hc (fun m hm => absurd hm (by simp))

/-- a QH core inside C[Q] closes the job -/
theorem core_close {need : Nat} {qm c : Nat} (H : HypJ G C uu e 7 (cqOf qm) F need) (hsub : (c &&& qm) = c)
    {pw : List (List Nat)} {Lf : List Nat} {A : Nat} (hcert : qhCert 7 (cqOf c) pw Lf A = true)
    {R : List (List Nat)} (hc : classOK F need R = true)
    (hall : (R.all fun m => (List.range 4).any fun u => decide (A < m.getD u 0)) = true) : False := by
  classical
  exact job_qh (H.restrict (fun a _ b _ => adjQ_cqOf_sub hsub a b) (cqOf_lt c)) (uu 0) hc hcert hall

/-- the sorted relabelling, packaged -/
theorem sorted_setup {need : Nat} (H : HypJ G C uu e 7 cq F need) (hiso : ∀ a < 7, ∃ b < 7, C.Adj (e a) (e b)) :
    ∃ e' : Nat → V, HypJ G C uu e' 7 (cqOf (qmOf C e')) F need ∧ sortedM (qmOf C e') ∧
      popc 21 (qmOf C e') = popc 21 (qmOf C e) ∧ ∀ a < 7, ∃ b < 7, C.Adj (e' a) (e' b) := by
  obtain ⟨τ, hτ, hinj, hs⟩ := exists_sorted C e
  exact ⟨fun a => e (τ a), H.reQ τ hτ hinj, hs, popc_qmOf_perm τ hτ hinj, hiso_perm τ hτ hinj hiso⟩

omit [Fintype V] in
/-- an isolated vertex of a survivor mask contradicts hiso -/
theorem iso_contra {qm : Nat} (hq : qmOf C e = qm) (hiso : ∀ a < 7, ∃ b < 7, C.Adj (e a) (e b)) (a : Nat) (ha : a < 7)
    (hno : ∀ b < 7, adjQ (cqOf qm) a b = false) : False := by
  obtain ⟨b, hb, h⟩ := hiso a ha
  have := (cQ_qmOf (C := C) (e := e) a b ha hb).1 h
  rw [hq, hno b hb] at this
  exact absurd this (by decide)

end K4D9P
end
