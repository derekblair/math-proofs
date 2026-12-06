module

public import K4D9U6.World

/-!
K4D9U6.R1 — soundness item S5 (LEAN_PLAN rev 16; K4D9U6 copy by nu3/mknu.py; native, Neon review pending). Mathlib.
The actual labelling lam(a) = N_U(e a) (bitmask `lamN`) passes every R1 test of the checker: a failing test gives a
C[Q]-path e a … e b (PathSpec) and a U-path uu v … uu u avoiding it (UPathS), which close to a C8 in G.
-/

@[expose] public section
namespace K4D9U6
open SimpleGraph K4D9C6 K4D10M Finset

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G C : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel C.Adj] {uu e : Nat → V} {q : Nat}
  {cq F : List (Nat × Nat)} {m : List Nat}

/-- the actual label of Q-vertex a: bit x set iff e a ~ uu x -/
def lamN (G : SimpleGraph V) [DecidableRel G.Adj] (uu e : Nat → V) (a : Nat) : Nat :=
  maskOf 6 fun x => decide (G.Adj (e a) (uu x))

theorem testBit_maskOf_iff (p : Nat → Bool) : ∀ q b, (maskOf q p).testBit b = (decide (b < q) && p b) := by
  intro q
  induction q with
  | zero => intro b; simp [maskOf]
  | succ q ih =>
    intro b
    rw [maskOf_succ]
    have hl := maskOf_lt p q
    by_cases hpq : p q = true
    · rw [if_pos hpq, Nat.add_comm]
      rcases Nat.lt_trichotomy b q with hb | hb | hb
      · rw [Nat.testBit_two_pow_add_gt hb, ih]
        simp [hb, show b < q + 1 by omega]
      · subst hb
        rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hl]; simp [hpq]
      · have : 2 ^ q + maskOf q p < 2 ^ b := by
          have : 2 ^ (q + 1) ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) hb
          rw [Nat.pow_succ] at this; omega
        rw [Nat.testBit_lt_two_pow this]; simp [show ¬ b < q + 1 by omega]
    · rw [if_neg hpq, Nat.add_zero, ih]
      by_cases hb : b = q
      · subst hb; simp [hpq]
      · by_cases hb' : b < q
        · simp [hb', show b < q + 1 by omega]
        · simp [hb', show ¬ b < q + 1 by omega]

theorem mem_lamN (a x : Nat) : mem (lamN G uu e a) x = true ↔ x < 6 ∧ G.Adj (e a) (uu x) := by
  rw [mem_iff_testBit, lamN, testBit_maskOf_iff]
  simp

theorem qchain (H : Hyp G C uu e q cq F m) : ∀ (l : List Nat) (a : Nat), walkOK (adjQ cq) a l →
    (∀ x ∈ a :: l, x < q) → vchain G.Adj ((a :: l).map e) := by
  intro l
  induction l with
  | nil => intro a _ _; trivial
  | cons w l ih =>
    intro a hw hq
    refine ⟨H.sc.1 ((H.cQ a (hq a (by simp)) w (hq w (by simp))).2 hw.1), ?_⟩
    exact ih w hw.2 (fun x hx => hq x (List.mem_cons_of_mem _ hx))

theorem getLast_map_lastOf : ∀ (l : List Nat) (a : Nat), ((a :: l).map e).getLast? = some (e (lastOf a l)) := by
  intro l
  induction l with
  | nil => intro a; simp [lastOf]
  | cons w l ih =>
    intro a
    have := ih w
    simp only [List.map_cons] at this ⊢
    rw [List.getLast?_cons_cons, this]; rfl

/-- the C8 of R1/R2/R3: a Q-path a…b (indices a :: l) and a G-path w from a G-neighbour of e b back to a G-neighbour of
e a, avoiding the Q-path, of total length 8 -/
theorem c8_qpath_w (H : Hyp G C uu e q cq F m) (a : Nat) (l : List Nat) (w : List V)
    (hwalk : walkOK (adjQ cq) a l) (hnd : (a :: l).Nodup) (hq : ∀ x ∈ a :: l, x < q)
    (hlen : l.length + 1 + w.length = 8) (hw0 : w ≠ []) (hwnd : w.Nodup) (hwch : vchain G.Adj w)
    (hwA : ∀ z ∈ w, z ∉ ((a :: l).map e)) (hj : ∀ y ∈ w.head?, G.Adj (e (lastOf a l)) y)
    (hc : ∀ y ∈ w.getLast?, G.Adj y (e a)) : False := by
  apply H.free
  apply c8_of_vchain G ((a :: l).map e ++ w)
  · simp only [List.length_append, List.length_map, List.length_cons]; omega
  · rw [List.nodup_append]
    refine ⟨?_, hwnd, ?_⟩
    · exact List.Nodup.map_on (fun x hx y hy hxy => H.einj x (hq x hx) y (hq y hy) hxy) hnd
    · intro z hz z' hz' hzz
      subst hzz; exact hwA z hz' hz
  · refine vchain_append _ _ _ (qchain H l a hwalk hq) hwch ?_
    intro x hx y hy
    rw [getLast_map_lastOf] at hx
    simp only [Option.mem_def, Option.some.injEq] at hx
    subst hx; exact hj y hy
  · intro x hx y hy
    rw [List.getLast?_append_of_ne_nil _ hw0] at hx
    simp only [List.map_cons, List.cons_append, List.head?_cons, Option.mem_def, Option.some.injEq] at hy
    subst hy; exact hc x hx

/-- the U-path of a `badUpT` entry, avoiding a given Q-path -/
theorem upath_avoid (H : Hyp G C uu e q cq F m) (v0 : V) (a : Nat) (l : List Nat) (hq : ∀ x ∈ a :: l, x < q)
    (extra : Finset V) (hex : ∀ z ∈ extra, ∀ w < 6, z ≠ uu w)
    {v u k s : Nat} (hs : l.length + 1 + extra.card ≤ s) (hb : badUpT F m v u k s = true) :
    ∃ w : List V, w.length = k ∧ w.head? = some (uu v) ∧ w.getLast? = some (uu u) ∧ w.Nodup ∧ vchain G.Adj w ∧
      ∀ z ∈ w, z ∉ ((a :: l).map e) ∧ z ∉ extra := by
  obtain ⟨sk⟩ := badUp_skel F m v u k s hb
  have hA : (((a :: l).map e).toFinset ∪ extra).card ≤ s := by
    have h1 := card_union_le ((a :: l).map e).toFinset extra
    have h2 := List.toFinset_card_le ((a :: l).map e)
    simp only [List.length_map, List.length_cons] at h2
    omega
  have hAU : ∀ w < 6, uu w ∉ ((a :: l).map e).toFinset ∪ extra := by
    intro w hw hm
    rcases mem_union.1 hm with hm | hm
    · simp only [List.mem_toFinset, List.mem_map] at hm
      obtain ⟨x, hx, hxe⟩ := hm
      exact H.ue w hw x (hq x hx) hxe.symm
    · exact hex _ hm w hw rfl
  obtain ⟨w, h1, h2, h3, h4, h5, h6⟩ := upath_G G F m uu H.uinj (XS G uu) (fun x y z h => XS_adj x y z h)
    (fun x y z h => XS_U x y z h) (fun x hx y hy hxy => XS_rB H.toU x y hx hy hxy)
    (fun x hx y hy hxy hF => (H.gU x hx y hy hxy).2 hF) v0 sk _ hA hAU
  refine ⟨w, h1, h2, h3, h4, h5, fun z hz => ?_⟩
  have := h6 z hz
  exact ⟨fun hm => this (mem_union_left _ (List.mem_toFinset.2 hm)),
    fun hm => this (mem_union_right _ hm)⟩

/-- R1 soundness: the actual labelling passes every R1 test -/
theorem r1_ok (H : Hyp G C uu e q cq F m) (v0 : V) (a b : Nat) :
    (mkCtx q cq F m).r1 a (lamN G uu e a) b (lamN G uu e b) = true := by
  unfold Ctx.r1
  simp only [Bool.or_eq_true]
  right
  rw [List.all_eq_true]
  intro uv _
  cases h : (mem (getLL (mkCtx q cq F m).r1forb a b) uv && mem (lamN G uu e a) (uv / 6) &&
      mem (lamN G uu e b) (uv % 6))
  · rfl
  · exfalso
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨hf, hla⟩, hlb⟩ := h
    obtain ⟨ha, hb, _, j, hj8, hj0, hpj, _, hbad⟩ := r1forb_spec q cq F m a b uv hf
    obtain ⟨_, hau⟩ := (mem_lamN a (uv / 6)).1 hla
    obtain ⟨_, hbv⟩ := (mem_lamN b (uv % 6)).1 hlb
    obtain ⟨_, _, _, hraw⟩ := get3_ptab_sound q cq a b j hpj
    obtain ⟨l, hl, hwalk, hnd, hlast, hlq⟩ := pjRaw_sound q cq a b j hraw
    have hq : ∀ x ∈ a :: l, x < q := by
      intro x hx; rcases List.mem_cons.1 hx with rfl | hx
      · exact ha
      · exact hlq x hx
    obtain ⟨w, h1, h2, h3, h4, h5, h6⟩ := upath_avoid H v0 a l hq ∅ (by simp) (by simp; omega) hbad
    have hw0 : w ≠ [] := by intro h; subst h; simp at h1; omega
    refine c8_qpath_w H a l w hwalk hnd hq (by omega) hw0 h4 h5 (fun z hz => (h6 z hz).1) ?_ ?_
    · intro y hy; rw [h2] at hy; simp only [Option.mem_def, Option.some.injEq] at hy; subst hy; rw [hlast]; exact hbv
    · intro y hy; rw [h3] at hy; simp only [Option.mem_def, Option.some.injEq] at hy; subst hy; exact hau.symm

end K4D9U6
end
