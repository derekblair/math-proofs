module

public import K4D9U3.R6

/-!
K4D9R.R7 — rule R7 for the NU = 3 checker: an 8-cycle among the *known* vertices U ∪ Q (native, Neon review pending).
On the labelled vertices `0..2` (= `uu 0..2`) and `3..q+2` (= `e 0..q-1`) the G-adjacencies known at a leaf are:
U–U from `F` (`gU`), U–Q from the labels (`lamN`: G-neighbours in U), Q–Q from `cq` (C ⊆ G). `c8ok asg w` checks that
`w` is an 8-cycle of known adjacencies; the actual labelling has none (C₈-freeness). `recL7` is `recL6` with the leaf
test strengthened by `wl.all (!c8ok asg ·)`; `chkX7` adds `.c8 i` leaves (cycle `wl[i]`); `not_hyp_of_rec7`.
-/

@[expose] public section
namespace K4D9R
open SimpleGraph K4D9C3 K4D9U3 K4D10M

/-! ### Bool part -/

def kadj (c : Ctx) (asg : List (Nat × Nat)) (x y : Nat) : Bool :=
  if x < 3 then (if y < 3 then (x != y && !isF c.F x y) else mem (lookup asg (y - 3)) x)
  else if y < 3 then mem (lookup asg (x - 3)) y else adjQ c.cq (x - 3) (y - 3)

def c8ok (c : Ctx) (asg : List (Nat × Nat)) (w : List Nat) : Bool :=
  w.length == 8 && decide w.Nodup && w.all (fun x => decide (x < 3 + c.q)) &&
    (List.range 8).all fun i => kadj c asg (w.getD i 0) (w.getD ((i + 1) % 8) 0)

def _root_.K4D9C3.Ctx.recL7 (c : Ctx) (wit : List (Nat × List Nat × List Nat)) (wl : List (List Nat)) :
    List Nat → List (Nat × Nat) → Bool
  | [], asg => c.wcheck asg && r6all c asg wit && wl.all (fun w => !c8ok c asg w)
  | a :: rest, asg => (List.range 8).any fun la =>
      popc 3 la + getL c.degQ a ≤ 9 && c.r1 a la a la && asg.all (fun p => c.r1 a la p.1 p.2) &&
        c.recL7 wit wl rest ((a, la) :: asg)

theorem recL7_le (c : Ctx) (wit : List (Nat × List Nat × List Nat)) (wl : List (List Nat)) :
    ∀ (rest : List Nat) (asg : List (Nat × Nat)), c.recL7 wit wl rest asg = true → c.recL6 wit rest asg = true := by
  intro rest
  induction rest with
  | nil =>
    intro asg h
    unfold Ctx.recL7 at h
    unfold Ctx.recL6
    simp only [Bool.and_eq_true] at h ⊢
    exact h.1
  | cons a rest ih =>
    intro asg h
    unfold Ctx.recL7 at h
    unfold Ctx.recL6
    obtain ⟨la, hla, h⟩ := List.any_eq_true.1 h
    refine List.any_eq_true.2 ⟨la, hla, ?_⟩
    simp only [Bool.and_eq_true] at h ⊢
    exact ⟨h.1, ih _ h.2⟩

theorem recL7_false_of_recL6 (c : Ctx) (wit : List (Nat × List Nat × List Nat)) (wl : List (List Nat))
    (rest : List Nat) (asg : List (Nat × Nat)) (h : c.recL6 wit rest asg = false) : c.recL7 wit wl rest asg = false := by
  cases h2 : c.recL7 wit wl rest asg
  · rfl
  · rw [recL7_le c wit wl rest asg h2] at h; exact absurd h (by decide)

inductive GX7
  | old (t : GX6)
  | c8 (i : Nat)
  | node (ch : List GX7)

def chkX7 (c : Ctx) (wit : List (Nat × List Nat × List Nat)) (wl : List (List Nat)) :
    List Nat → List (Nat × Nat) → GX7 → Bool
  | rest, asg, .old t => chkX6 c wit rest asg t
  | [], asg, .c8 i => c8ok c asg (wl.getD i [])
  | a :: rest, asg, .node ch =>
      (List.range 8).all fun la => !(K4D9U3.cond c a la asg) || capAny c ((a, la) :: asg) ||
        chkX7 c wit wl rest ((a, la) :: asg) (ch.getD la (.old (.old .skip)))
  | _, _, _ => false

theorem c8_leaf (c : Ctx) (wl : List (List Nat)) (asg : List (Nat × Nat)) (i : Nat)
    (h : c8ok c asg (wl.getD i []) = true) : wl.all (fun w => !c8ok c asg w) = false := by
  by_cases hi : i < wl.length
  · rw [← List.getElem_eq_getD (h := hi)] at h
    cases h2 : wl.all (fun w => !c8ok c asg w)
    · rfl
    · have := List.all_eq_true.1 h2 _ (List.getElem_mem hi)
      rw [h] at this; exact absurd this (by decide)
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at h
    simp [c8ok] at h

theorem chkX7_sound (c : Ctx) (wit : List (Nat × List Nat × List Nat)) (wl : List (List Nat)) :
    ∀ (rest : List Nat) (asg : List (Nat × Nat)) (t : GX7),
    invB rest asg = true → chkX7 c wit wl rest asg t = true → c.recL7 wit wl rest asg = false := by
  intro rest
  induction rest with
  | nil =>
    intro asg t hinv h
    cases t with
    | old t =>
      exact recL7_false_of_recL6 c wit wl [] asg (chkX6_sound c wit [] asg t hinv (by simpa only [chkX7] using h))
    | c8 i =>
      unfold Ctx.recL7
      simp only [chkX7] at h
      rw [c8_leaf c wl asg i h, Bool.and_false]
    | node ch => simp [chkX7] at h
  | cons a rest ih =>
    intro asg t hinv h
    cases t with
    | old t =>
      exact recL7_false_of_recL6 c wit wl (a :: rest) asg
        (chkX6_sound c wit (a :: rest) asg t hinv (by simpa only [chkX7] using h))
    | c8 i => simp [chkX7] at h
    | node ch =>
      simp only [chkX7, List.all_eq_true] at h
      unfold Ctx.recL7
      rw [List.any_eq_false]
      intro la hla hc
      have h1 := h la hla
      simp only [Bool.and_eq_true] at hc
      obtain ⟨hcond, hrec⟩ := hc
      have hcond' : K4D9U3.cond c a la asg = true := by
        simp only [K4D9U3.cond, Bool.and_eq_true]; exact hcond
      obtain ⟨hi, _⟩ := invB_cons a la rest asg hinv
      rw [hcond'] at h1
      simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true] at h1
      rcases h1 with h1 | h1
      · have h2 := capAny_sound c rest _ hi h1
        rw [recL6_le c wit rest _ (recL7_le c wit wl rest _ hrec)] at h2; exact absurd h2 (by decide)
      · rw [ih _ _ hi h1] at hrec; exact absurd hrec (by decide)

/-- combine step above the cut (recL7 version of `recL_consX`) -/
theorem recL7_consX (c : Ctx) (wit : List (Nat × List Nat × List Nat)) (wl : List (List Nat)) (a : Nat)
    (rest : List Nat) (asg : List (Nat × Nat)) (hinv : invB (a :: rest) asg = true)
    (h : ∀ la, la < 8 → K4D9U3.cond c a la asg = false ∨ capAny c ((a, la) :: asg) = true ∨
      c.recL7 wit wl rest ((a, la) :: asg) = false) : c.recL7 wit wl (a :: rest) asg = false := by
  unfold Ctx.recL7
  rw [List.any_eq_false]
  intro la hla hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨hcond, hrec⟩ := hc
  obtain ⟨hi, _⟩ := invB_cons a la rest asg hinv
  rcases h la (List.mem_range.1 hla) with h1 | h1 | h1
  · have : K4D9U3.cond c a la asg = true := by simp only [K4D9U3.cond, Bool.and_eq_true]; exact hcond
    rw [this] at h1; exact absurd h1 (by decide)
  · have h2 := capAny_sound c rest _ hi h1
    rw [recL6_le c wit rest _ (recL7_le c wit wl rest _ hrec)] at h2; exact absurd h2 (by decide)
  · rw [h1] at hrec; exact absurd hrec (by decide)

/-! ### graph part -/

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G C : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel C.Adj] {uu e : Nat → V} {q : Nat}
  {cq F : List (Nat × Nat)} {m : List Nat}

/-- the vertex of a node code: `x < 3` is `uu x`, else `e (x - 3)` -/
def vtx (uu e : Nat → V) (x : Nat) : V := if x < 3 then uu x else e (x - 3)

theorem kadj_sound (H : Hyp G C uu e q cq F m) {asg : List (Nat × Nat)} (hlk : ∀ a < q, lookup asg a = lamN G uu e a)
    {x y : Nat} (hx : x < 3 + q) (hy : y < 3 + q) (h : kadj (mkCtx q cq F m) asg x y = true) :
    G.Adj (vtx uu e x) (vtx uu e y) := by
  unfold kadj at h
  unfold vtx
  by_cases hx3 : x < 3 <;> by_cases hy3 : y < 3 <;> simp only [hx3, hy3, if_true, if_false] at h ⊢
  · rw [mkCtx_F] at h
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true'] at h
    exact (H.gU x hx3 y hy3 h.1).2 h.2
  · rw [hlk (y - 3) (by omega)] at h
    exact ((mem_lamN (y - 3) x).1 h).2.symm
  · rw [hlk (x - 3) (by omega)] at h
    exact ((mem_lamN (x - 3) y).1 h).2
  · rw [mkCtx_cq] at h
    exact H.sc.1 ((H.cQ (x - 3) (by omega) (y - 3) (by omega)).2 h)

theorem vtx_inj (H : Hyp G C uu e q cq F m) {x y : Nat} (hx : x < 3 + q) (hy : y < 3 + q)
    (h : vtx uu e x = vtx uu e y) : x = y := by
  unfold vtx at h
  by_cases hx3 : x < 3 <;> by_cases hy3 : y < 3 <;> simp only [hx3, hy3, if_true, if_false] at h
  · exact H.uinj x hx3 y hy3 h
  · exact absurd h (H.ue x hx3 (y - 3) (by omega))
  · exact absurd h.symm (H.ue y hy3 (x - 3) (by omega))
  · have := H.einj (x - 3) (by omega) (y - 3) (by omega) h
    omega

theorem c8ok_false (H : Hyp G C uu e q cq F m) {asg : List (Nat × Nat)} (hlk : ∀ a < q, lookup asg a = lamN G uu e a)
    (w : List Nat) : c8ok (mkCtx q cq F m) asg w = false := by
  cases h : c8ok (mkCtx q cq F m) asg w
  · rfl
  exfalso
  simp only [c8ok, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨hlen, hnd⟩, hlt⟩, hk⟩ := h
  rw [mkCtx_q] at hlt
  match w, hlen with
  | [x0, x1, x2, x3, x4, x5, x6, x7], _ =>
    have hl : ∀ x ∈ [x0, x1, x2, x3, x4, x5, x6, x7], x < 3 + q := hlt
    have hm : ∀ i < 8, [x0, x1, x2, x3, x4, x5, x6, x7].getD i 0 ∈ [x0, x1, x2, x3, x4, x5, x6, x7] := fun i hi => by
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    have k : ∀ i < 8, G.Adj (vtx uu e ([x0, x1, x2, x3, x4, x5, x6, x7].getD i 0))
        (vtx uu e ([x0, x1, x2, x3, x4, x5, x6, x7].getD ((i + 1) % 8) 0)) := fun i hi =>
      kadj_sound H hlk (hl _ (hm i hi)) (hl _ (hm _ (Nat.mod_lt _ (by omega)))) (hk i (List.mem_range.2 hi))
    have h01 : G.Adj (vtx uu e x0) (vtx uu e x1) := k 0 (by omega)
    have h12 : G.Adj (vtx uu e x1) (vtx uu e x2) := k 1 (by omega)
    have h23 : G.Adj (vtx uu e x2) (vtx uu e x3) := k 2 (by omega)
    have h34 : G.Adj (vtx uu e x3) (vtx uu e x4) := k 3 (by omega)
    have h45 : G.Adj (vtx uu e x4) (vtx uu e x5) := k 4 (by omega)
    have h56 : G.Adj (vtx uu e x5) (vtx uu e x6) := k 5 (by omega)
    have h67 : G.Adj (vtx uu e x6) (vtx uu e x7) := k 6 (by omega)
    have h70 : G.Adj (vtx uu e x7) (vtx uu e x0) := k 7 (by omega)
    apply H.free
    have hnd' : ([x0, x1, x2, x3, x4, x5, x6, x7].map (vtx uu e)).Nodup :=
      List.Nodup.map_on (fun a ha b hb hab => vtx_inj H (hl a ha) (hl b hb) hab) hnd
    simp only [List.map_cons, List.map_nil] at hnd'
    exact c8_list G _ _ _ _ _ _ _ _ hnd' h01 h12 h23 h34 h45 h56 h67 h70

theorem recL7_true (H : Hyp G C uu e q cq F m) (v0 : V) (wit : List (Nat × List Nat × List Nat))
    (wl : List (List Nat)) :
    ∀ (rest : List Nat) (asg : List (Nat × Nat)),
    (∀ p ∈ asg, p.2 = lamN G uu e p.1) → (∀ a ∈ rest, a < q) → (∀ a < q, a ∈ rest ∨ ∃ p ∈ asg, p.1 = a) →
    (mkCtx q cq F m).recL7 wit wl rest asg = true := by
  intro rest
  induction rest with
  | nil =>
    intro asg hasg _ hcov
    unfold Ctx.recL7
    have hlk : ∀ a < q, lookup asg a = lamN G uu e a := by
      intro a ha
      refine lookup_eq asg hasg a ?_
      rcases hcov a ha with h | h
      · simp at h
      · exact h
    rw [Bool.and_eq_true, Bool.and_eq_true]
    refine ⟨⟨wcheck_true H v0 asg hlk, r6_true H v0 asg hlk wit⟩, ?_⟩
    exact List.all_eq_true.2 fun w _ => by rw [c8ok_false H hlk w]; rfl
  | cons a rest ih =>
    intro asg hasg hrest hcov
    unfold Ctx.recL7
    have ha := hrest a (by simp)
    refine List.any_eq_true.2 ⟨lamN G uu e a, List.mem_range.2 (lamN_lt a), ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨deg_ok H a ha, r1_ok H v0 a a⟩, ?_⟩, ?_⟩
    · rw [List.all_eq_true]
      intro p hp
      rw [hasg p hp]; exact r1_ok H v0 a p.1
    · apply ih
      · intro p hp
        rcases List.mem_cons.1 hp with rfl | hp
        · rfl
        · exact hasg p hp
      · exact fun x hx => hrest x (List.mem_cons_of_mem _ hx)
      · intro x hx
        rcases hcov x hx with h | ⟨p, hp, hpx⟩
        · rcases List.mem_cons.1 h with rfl | h
          · exact Or.inr ⟨(x, lamN G uu e x), by simp, rfl⟩
          · exact Or.inl h
        · exact Or.inr ⟨p, List.mem_cons_of_mem _ hp, hpx⟩

theorem not_hyp_of_rec7 (c : Ctx) (ord : List Nat) (wit : List (Nat × List Nat × List Nat)) (wl : List (List Nat))
    (hc : mkCtx q cq F m = c) (ho : orderQ c = ord) (h1 : c.recL7 wit wl ord [] = false) : ¬ Hyp G C uu e q cq F m := by
  intro H
  subst hc; subst ho
  rw [recL7_true H (uu 0) wit wl (orderQ (mkCtx q cq F m)) []
    (by intro p hp; simp at hp)
    (fun a ha => by have := (mem_orderQ _ a).1 ha; rwa [mkCtx_q] at this)
    (fun a ha => Or.inl (by rw [mem_orderQ, mkCtx_q]; exact ha))] at h1
  exact absurd h1 (by decide)

end K4D9R
end
