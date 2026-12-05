module

public import K4D9U3.R1
public import K4D9U3.Bits

/-!
K4D9U3.W — soundness item S6 (R2, R3; LEAN_PLAN rev 16; K4D9U3 copy by nu3/mknu.py; native, Neon review pending). Mathlib.
For a W-vertex t (a C-neighbour of uu u outside U ∪ Q), S_t = N_Q(t) (bitmask `St`) avoids bmask (else a C8
u t a…b v…u), has no 7-vertex path between two of its vertices (else t a…b t), and covers every C[Q]-edge with no end
labelled u (strong clique with the C-edge (uu u) t). So a minimal admissible S ⊆ S_t exists (`adm_sub`). For distinct
W-vertices t of u and t' of v, submasks of S_t, S_t' are compatible (else a C8 u t a…b t' v…u).
-/

@[expose] public section
namespace K4D9U3
open SimpleGraph K4D9C3 K4D10M Finset

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G C : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel C.Adj] {uu e : Nat → V} {q : Nat}
  {cq F : List (Nat × Nat)} {m : List Nat}

def Qset (e : Nat → V) (q : Nat) : Finset V := (Finset.range q).image e

/-- W-neighbours of uu u: C-neighbours outside U ∪ Q -/
def NWC (C : SimpleGraph V) [DecidableRel C.Adj] (uu e : Nat → V) (q u : Nat) : Finset V :=
  (C.neighborFinset (uu u) \ Uset uu) \ Qset e q

/-- S_t = N_Q(t) as a bitmask -/
def St (G : SimpleGraph V) [DecidableRel G.Adj] (e : Nat → V) (q : Nat) (t : V) : Nat :=
  maskOf q fun a => decide (G.Adj t (e a))

theorem mem_St (t : V) (a : Nat) : mem (St G e q t) a = true ↔ a < q ∧ G.Adj t (e a) := by
  rw [mem_iff_testBit, St, testBit_maskOf_iff]; simp

theorem notQ_of_NWC {t : V} {u : Nat} (ht : t ∈ NWC C uu e q u) : ∀ a < q, t ≠ e a := by
  intro a ha h
  simp only [NWC, mem_sdiff] at ht
  exact ht.2 (mem_image.2 ⟨a, mem_range.2 ha, h.symm⟩)

theorem notU_of_NWC {t : V} {u : Nat} (ht : t ∈ NWC C uu e q u) : ∀ w < 3, t ≠ uu w := by
  intro w hw h
  simp only [NWC, mem_sdiff] at ht
  exact ht.1.2 (mem_Uset.2 ⟨w, hw, h.symm⟩)

theorem cadj_of_NWC {t : V} {u : Nat} (ht : t ∈ NWC C uu e q u) : C.Adj (uu u) t := by
  simp only [NWC, mem_sdiff, mem_neighborFinset] at ht; exact ht.1.1

theorem and_common {x y : Nat} (h : (x &&& y == 0) = false) : ∃ b, mem x b = true ∧ mem y b = true := by
  apply Classical.byContradiction
  intro hn
  have : x &&& y = 0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.zero_testBit]
    cases hx : x.testBit i <;> cases hy : y.testBit i <;> simp
    exact hn ⟨i, by rw [mem_iff_testBit]; exact hx, by rw [mem_iff_testBit]; exact hy⟩
  rw [this] at h; exact absurd h (by decide)

theorem and_zero_of_sub {x T S : Nat} (h : x &&& S = 0) (hs : Sub T S) : x &&& T = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.zero_testBit]
  cases hx : x.testBit i <;> cases hT : T.testBit i <;> simp
  have hS := hs i (by rw [mem_iff_testBit]; exact hT)
  rw [mem_iff_testBit] at hS
  have := congrArg (fun z => z.testBit i) h
  simp only [Nat.testBit_and, hx, hS, Nat.zero_testBit] at this
  exact absurd this (by decide)

theorem mkCtx_q : (mkCtx q cq F m).q = q := rfl
theorem mkCtx_cq : (mkCtx q cq F m).cq = cq := rfl

/-- singleton membership in a list (the vertex t is not on the Q-path) -/
theorem t_notin_qpath {t : V} {u : Nat} (ht : t ∈ NWC C uu e q u) (a : Nat) (l : List Nat) (hq : ∀ x ∈ a :: l, x < q) :
    t ∉ (a :: l).map e := by
  intro hm
  simp only [List.mem_map] at hm
  obtain ⟨x, hx, hxe⟩ := hm
  exact notQ_of_NWC ht x (hq x hx) hxe.symm

theorem qpath_of_pj (a b j : Nat) (hpj : pjT q cq a b j = true) :
    ∃ l : List Nat, l.length + 1 = j ∧ walkOK (adjQ cq) a l ∧ (a :: l).Nodup ∧ lastOf a l = b ∧ ∀ x ∈ a :: l, x < q := by
  obtain ⟨ha, _, _, hraw⟩ := get3_ptab_sound q cq a b j hpj
  obtain ⟨l, hl, hwalk, hnd, hlast, hlq⟩ := pjRaw_sound q cq a b j hraw
  refine ⟨l, hl, hwalk, hnd, hlast, fun x hx => ?_⟩
  rcases List.mem_cons.1 hx with rfl | hx
  · exact ha
  · exact hlq x hx

/-- (a) S_t avoids bmask -/
theorem St_bfree (H : Hyp G C uu e q cq F m) (v0 : V) (asg : List (Nat × Nat))
    (hlk : ∀ a < q, lookup asg a = lamN G uu e a) {u : Nat} {t : V} (ht : t ∈ NWC C uu e q u) (a : Nat)
    (hS : mem (St G e q t) a = true) : mem ((mkCtx q cq F m).bmask asg u) a = false := by
  cases hB : mem ((mkCtx q cq F m).bmask asg u) a
  · rfl
  · exfalso
    obtain ⟨b, hb, v, _, hlv, hr⟩ := bmask_bit _ asg u a hB
    rw [mkCtx_q] at hb
    rw [hlk b hb] at hlv
    obtain ⟨_, hbv⟩ := (mem_lamN b v).1 hlv
    obtain ⟨_, _, _, _, j, _, _, hpj, _, hbad⟩ := r2bad_spec q cq F m u b v a hr
    obtain ⟨l, hl, hwalk, hnd, hlast, hq⟩ := qpath_of_pj a b j hpj
    have hta := ((mem_St t a).1 hS).2
    obtain ⟨w0, h1, h2, h3, h4, h5, h6⟩ := upath_avoid H v0 a l hq {t}
      (fun z hz => by rw [mem_singleton] at hz; subst hz; exact notU_of_NWC ht) (by simp; omega) hbad
    have hw0 : w0 ≠ [] := by intro h; subst h; simp at h1; omega
    refine c8_qpath_w H a l (w0 ++ [t]) hwalk hnd hq (by simp; omega) (by simp) ?_ ?_ ?_ ?_ ?_
    · rw [List.nodup_append]
      refine ⟨h4, List.nodup_singleton t, ?_⟩
      intro z hz z' hz' hzz; simp at hz'; subst hz'; subst hzz; exact (h6 z hz).2 (mem_singleton_self _)
    · refine vchain_append _ _ _ h5 trivial ?_
      intro x hx y hy
      rw [h3] at hx; simp only [Option.mem_def, Option.some.injEq] at hx
      simp at hy; subst hx; subst hy
      exact H.sc.1 (cadj_of_NWC ht)
    · intro z hz
      rcases List.mem_append.1 hz with hz | hz
      · exact (h6 z hz).1
      · simp at hz; subst hz; exact t_notin_qpath ht a l hq
    · intro y hy
      rw [List.head?_append_of_ne_nil _ hw0, h2] at hy
      simp only [Option.mem_def, Option.some.injEq] at hy; subst hy; rw [hlast]; exact hbv
    · intro y hy
      simp at hy; subst hy; exact hta

/-- (b) S_t is Ham-free -/
theorem St_hamfree (H : Hyp G C uu e q cq F m) {u : Nat} {t : V} (ht : t ∈ NWC C uu e q u) :
    (mkCtx q cq F m).hamfree (St G e q t) = true := by
  unfold Ctx.hamfree
  rw [List.all_eq_true]
  intro a _
  cases hS : mem (St G e q t) a
  · rfl
  · simp only [Bool.not_true, Bool.false_or]
    cases hz : (getL (mkCtx q cq F m).h7 a &&& St G e q t == 0)
    · exfalso
      obtain ⟨b, hb7, hbS⟩ := and_common hz
      obtain ⟨_, _, _, hpj⟩ := h7_spec q cq F m a b hb7
      obtain ⟨l, hl, hwalk, hnd, hlast, hq⟩ := qpath_of_pj a b 7 hpj
      refine c8_qpath_w H a l [t] hwalk hnd hq (by simp; omega) (by simp) (List.nodup_singleton t) trivial ?_ ?_ ?_
      · intro z hz; simp at hz; subst hz; exact t_notin_qpath ht a l hq
      · intro y hy; simp at hy; subst hy; rw [hlast]; exact ((mem_St t b).1 hbS).2.symm
      · intro y hy; simp at hy; subst hy; exact ((mem_St t a).1 hS).2
    · rfl

theorem adjQ_of_mem {cq : List (Nat × Nat)} {a b : Nat} (h : (a, b) ∈ cq) : adjQ cq a b = true := by
  unfold adjQ
  exact List.any_eq_true.2 ⟨(a, b), h, by simp⟩

/-- (c) S_t covers -/
theorem St_cover (H : Hyp G C uu e q cq F m) (asg : List (Nat × Nat))
    (hlk : ∀ a < q, lookup asg a = lamN G uu e a) {u : Nat} (hu : u < 3) {t : V} (ht : t ∈ NWC C uu e q u) :
    (mkCtx q cq F m).coverOK asg u (St G e q t) = true := by
  unfold Ctx.coverOK
  rw [mkCtx_cq, List.all_eq_true]
  intro p hp
  obtain ⟨ha, hb⟩ := H.cqlt p hp
  have hab : C.Adj (e p.1) (e p.2) := (H.cQ p.1 ha p.2 hb).2 (adjQ_of_mem hp)
  rw [hlk p.1 ha, hlk p.2 hb]
  rcases H.sc.2 _ _ _ _ (cadj_of_NWC ht) hab with h | h | h | h | h | h | h | h
  · exact absurd h (H.ue u hu p.1 ha)
  · exact absurd h (H.ue u hu p.2 hb)
  · exact absurd h (notQ_of_NWC ht p.1 ha)
  · exact absurd h (notQ_of_NWC ht p.2 hb)
  · simp [(mem_lamN p.1 u).2 ⟨hu, h.symm⟩]
  · simp [(mem_lamN p.2 u).2 ⟨hu, h.symm⟩]
  · simp [(mem_St t p.1).2 ⟨ha, h⟩]
  · simp [(mem_St t p.2).2 ⟨hb, h⟩]

theorem hamfree_sub (c : Ctx) {T S : Nat} (h : c.hamfree S = true) (hs : Sub T S) : c.hamfree T = true := by
  unfold Ctx.hamfree at h ⊢
  rw [List.all_eq_true] at h ⊢
  intro a ha
  cases hT : mem T a
  · rfl
  · have := h a ha
    rw [hs a hT] at this
    simp only [Bool.not_true, Bool.false_or, beq_iff_eq] at this
    simp [and_zero_of_sub this hs]

/-- (d) a minimal admissible S inside S_t -/
theorem adm_sub (H : Hyp G C uu e q cq F m) (v0 : V) (asg : List (Nat × Nat))
    (hlk : ∀ a < q, lookup asg a = lamN G uu e a) {u : Nat} (hu : u < 3) {t : V} (ht : t ∈ NWC C uu e q u) :
    ∃ T ∈ (mkCtx q cq F m).adm asg u, Sub T (St G e q t) := by
  obtain ⟨T, hT, hle, hcov, hmin⟩ := minimal_sub ((mkCtx q cq F m).coverOK asg u) (St G e q t)
    (St_cover H asg hlk hu ht)
  refine ⟨T, ?_, hT⟩
  unfold Ctx.adm
  simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, List.all_eq_true]
  refine ⟨?_, ⟨⟨⟨?_, ?_⟩, hcov⟩, ?_⟩⟩
  · rw [mkCtx_q]
    have := maskOf_lt (fun a => decide (G.Adj t (e a))) q
    simp only [St] at hle; omega
  · cases hz : (T &&& (mkCtx q cq F m).bmask asg u == 0)
    · obtain ⟨b, hbT, hbB⟩ := and_common hz
      rw [St_bfree H v0 asg hlk ht b (hT b hbT)] at hbB; exact absurd hbB (by decide)
    · rfl
  · exact hamfree_sub _ (St_hamfree H ht) hT
  · intro i _
    cases hi : mem T i
    · rfl
    · simp [hmin i hi]

/-- (e) R3: compatibility of submasks of S_t and S_t' for distinct t, t' -/
theorem St_compat (H : Hyp G C uu e q cq F m) (v0 : V) {u v : Nat} {t t' : V}
    (ht : t ∈ NWC C uu e q u) (ht' : t' ∈ NWC C uu e q v) (htt : t ≠ t') {T T' : Nat}
    (hT : Sub T (St G e q t)) (hT' : Sub T' (St G e q t')) : (mkCtx q cq F m).compat u T v T' = true := by
  unfold Ctx.compat
  rw [List.all_eq_true]
  intro a _
  cases hTa : mem T a
  · rfl
  · simp only [Bool.not_true, Bool.false_or]
    cases hz : ((((mkCtx q cq F m).conf.getD u []).getD v []).getD a 0 &&& T' == 0)
    · exfalso
      obtain ⟨b, hbc, hbT⟩ := and_common hz
      obtain ⟨_, _, _, _, j, _, _, hpj, _, hbad⟩ := conf_spec q cq F m u v a b hbc
      obtain ⟨l, hl, hwalk, hnd, hlast, hq⟩ := qpath_of_pj a b j hpj
      have hta := ((mem_St t a).1 (hT a hTa)).2
      have htb := ((mem_St t' b).1 (hT' b hbT)).2
      have hex : ∀ z ∈ ({t, t'} : Finset V), ∀ w < 3, z ≠ uu w := by
        intro z hz w hw
        rcases mem_insert.1 hz with rfl | hz
        · exact notU_of_NWC ht w hw
        · rw [mem_singleton] at hz; subst hz; exact notU_of_NWC ht' w hw
      have hcard : ({t, t'} : Finset V).card = 2 := card_pair htt
      obtain ⟨w0, h1, h2, h3, h4, h5, h6⟩ := upath_avoid H v0 a l hq {t, t'} hex (by rw [hcard]; omega) hbad
      have hw0 : w0 ≠ [] := by intro h; subst h; simp at h1; omega
      have n1 : t ∉ w0 := fun h => (h6 t h).2 (by simp)
      have n2 : t' ∉ w0 := fun h => (h6 t' h).2 (by simp)
      have hl : (t' :: (w0 ++ [t])) = [t'] ++ (w0 ++ [t]) := rfl
      have hl2 : (t' :: (w0 ++ [t])) = (t' :: w0) ++ [t] := rfl
      refine c8_qpath_w H a l (t' :: (w0 ++ [t])) hwalk hnd hq (by simp; omega) (by simp) ?_ ?_ ?_ ?_ ?_
      · refine List.nodup_cons.2 ⟨?_, ?_⟩
        · simp only [List.mem_append, List.mem_singleton, not_or]; exact ⟨n2, Ne.symm htt⟩
        · rw [List.nodup_append]
          refine ⟨h4, List.nodup_singleton t, ?_⟩
          intro z hz z' hz' hzz; simp at hz'; subst hz'; subst hzz; exact n1 hz
      · rw [hl]
        refine vchain_append _ _ _ trivial (vchain_append _ _ _ h5 trivial ?_) ?_
        · intro x hx y hy
          rw [h3] at hx; simp only [Option.mem_def, Option.some.injEq] at hx
          simp at hy; subst hx; subst hy
          exact H.sc.1 (cadj_of_NWC ht)
        · intro x hx y hy
          simp at hx; subst hx
          rw [List.head?_append_of_ne_nil _ hw0, h2] at hy
          simp only [Option.mem_def, Option.some.injEq] at hy; subst hy
          exact (H.sc.1 (cadj_of_NWC ht')).symm
      · intro z hz
        simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | hz | rfl
        · exact t_notin_qpath ht' a l hq
        · exact (h6 z hz).1
        · exact t_notin_qpath ht a l hq
      · intro y hy; simp at hy; subst hy; rw [hlast]; exact htb.symm
      · intro y hy
        rw [hl2, List.getLast?_append] at hy; simp at hy; subst hy; exact hta
    · rfl

end K4D9U3
end
