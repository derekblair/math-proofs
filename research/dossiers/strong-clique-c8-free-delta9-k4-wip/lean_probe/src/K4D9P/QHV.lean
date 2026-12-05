module

public import K4D9P.QH
public import K4D9P.Cell43.BadQ

/-!
K4D9P.QHV — Lemma QH without U (cell (3,3) at Δ = 9; native, Neon review pending). Mathlib.
`HQ G C e q cq`: G is C₈-free, C ⊆ G a strong clique, Q = e[0, q) injective, every listed cq-edge a C-edge. Under a QH
certificate every C-neighbour t of a vertex x ∉ Q lies in Q (else S_x, S_t cover cq and a 6-path gives the C₈
x p … p' t x, or S_t ∉ Lf gives t p … p' t), hence deg_C(x) ≤ |S_x| ≤ A (`HQ.deg`). `CoreQ A c`: this bound for every
7-vertex Q ⊇ c; `coreQ_close` reads it off a Q-list tree root (`PQ`), keeping the survivors.
-/

@[expose] public section
namespace K4D9P
open SimpleGraph K4D9C K4D10M Finset K4D9P.Cell43

universe u

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G C : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel C.Adj] {e : Nat → V} {q : Nat}
  {cq : List (Nat × Nat)}

/-- U-free hypotheses for Lemma QH -/
structure HQ (G C : SimpleGraph V) (e : Nat → V) (q : Nat) (cq : List (Nat × Nat)) : Prop where
  sc : SC G C
  free : ¬ cycleGraph 8 ⊑ G
  einj : ∀ a < q, ∀ b < q, e a = e b → a = b
  cQ : ∀ a < q, ∀ b < q, adjQ cq a b = true → C.Adj (e a) (e b)
  cqlt : ∀ p ∈ cq, p.1 < q ∧ p.2 < q

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [DecidableRel C.Adj] in
theorem HQ.qchain (H : HQ G C e q cq) : ∀ (l : List Nat) (a : Nat), walkOK (adjQ cq) a l →
    (∀ x ∈ a :: l, x < q) → vchain G.Adj ((a :: l).map e) := by
  intro l
  induction l with
  | nil => intro a _ _; trivial
  | cons w l ih =>
    intro a hw hq
    refine ⟨H.sc.1 (H.cQ a (hq a (by simp)) w (hq w (by simp)) hw.1), ?_⟩
    exact ih w hw.2 (fun x hx => hq x (List.mem_cons_of_mem _ hx))

omit [DecidableRel G.Adj] [DecidableRel C.Adj] in
theorem HQ.c8_qpath (H : HQ G C e q cq) (a : Nat) (l : List Nat) (w : List V)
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
  · refine vchain_append _ _ _ (H.qchain l a hwalk hq) hwch ?_
    intro x hx y hy
    rw [getLast_map_lastOf] at hx
    simp only [Option.mem_def, Option.some.injEq] at hx
    subst hx; exact hj y hy
  · intro x hx y hy
    rw [List.getLast?_append_of_ne_nil _ hw0] at hx
    simp only [List.map_cons, List.cons_append, List.head?_cons, Option.mem_def, Option.some.injEq] at hy
    subst hy; exact hc x hx

theorem HQ.St_in_Lf (H : HQ G C e q cq) {pw : List (List Nat)} {Lf : List Nat} {A : Nat}
    (hc : qhCert q cq pw Lf A = true) {t : V} (htq : ∀ a < q, t ≠ e a) : St G e q t ∈ Lf := by
  simp only [qhCert, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨hv, hr⟩, _⟩, _⟩ := hc
  have h := List.all_eq_true.1 hr _ (List.mem_range.2 (St_lt (G := G) (e := e) (q := q) t))
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · exact List.contains_iff_mem.1 h
  · exfalso
    obtain ⟨a, l, hwalk, hnd, hq, hl, hS, hT⟩ := hasP_elim hv h
    refine H.c8_qpath a l [t] hwalk hnd hq (by simp; omega) (by simp) (List.nodup_singleton t) trivial ?_ ?_ ?_
    · intro z hz; simp at hz; subst hz
      intro hm; simp only [List.mem_map] at hm
      obtain ⟨x, hx, hxe⟩ := hm
      exact htq x (hq x hx) hxe.symm
    · intro y hy; simp at hy; subst hy; exact ((mem_St t _).1 hT).2.symm
    · intro y hy; simp at hy; subst hy; exact ((mem_St t a).1 hS).2

/-- QH (b) without U: a C-neighbour outside Q of a vertex outside Q contradicts the certificate -/
theorem HQ.no_out (H : HQ G C e q cq) {pw : List (List Nat)} {Lf : List Nat} {A : Nat}
    (hc : qhCert q cq pw Lf A = true) {x t : V} (hx : ∀ a < q, x ≠ e a) (hxt : C.Adj x t)
    (ht : ∀ a < q, t ≠ e a) : False := by
  have hS := H.St_in_Lf hc hx
  have hT := H.St_in_Lf hc ht
  simp only [qhCert, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨hv, _⟩, hpair⟩, _⟩ := hc
  have hp := List.all_eq_true.1 (List.all_eq_true.1 hpair _ hS) _ hT
  have hcov : coverC cq (St G e q x) (St G e q t) = true := by
    unfold coverC
    rw [List.all_eq_true]
    intro p hp
    obtain ⟨ha, hb⟩ := H.cqlt p hp
    have hab : C.Adj (e p.1) (e p.2) := H.cQ p.1 ha p.2 hb (adjQ_of_mem hp)
    rcases H.sc.2 _ _ _ _ hxt hab with h | h | h | h | h | h | h | h
    · exact absurd h (hx p.1 ha)
    · exact absurd h (hx p.2 hb)
    · exact absurd h (ht p.1 ha)
    · exact absurd h (ht p.2 hb)
    · simp [(mem_St x p.1).2 ⟨ha, h⟩]
    · simp [(mem_St x p.2).2 ⟨hb, h⟩]
    · simp [(mem_St t p.1).2 ⟨ha, h⟩]
    · simp [(mem_St t p.2).2 ⟨hb, h⟩]
  rw [hcov, Bool.not_true, Bool.false_or] at hp
  obtain ⟨a, l, hwalk, hnd, hq, hl, hSa, hTb⟩ := hasP_elim hv hp
  have htu : t ≠ x := (C.ne_of_adj hxt).symm
  refine H.c8_qpath a l [t, x] hwalk hnd hq (by simp; omega) (by simp) ?_ ?_ ?_ ?_ ?_
  · simp [htu]
  · exact ⟨(H.sc.1 hxt).symm, trivial⟩
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    intro hm; simp only [List.mem_map] at hm
    obtain ⟨y, hy, hye⟩ := hm
    rcases hz with rfl | rfl
    · exact ht y (hq y hy) hye.symm
    · exact hx y (hq y hy) hye.symm
  · intro y hy; simp at hy; subst hy; exact ((mem_St t _).1 hTb).2.symm
  · intro y hy; simp at hy; subst hy; exact ((mem_St x a).1 hSa).2

/-- QH without U: deg_C(x) ≤ A for every x ∉ Q -/
theorem HQ.deg (H : HQ G C e q cq) {pw : List (List Nat)} {Lf : List Nat} {A : Nat}
    (hc : qhCert q cq pw Lf A = true) {x : V} (hx : ∀ a < q, x ≠ e a) : (C.neighborFinset x).card ≤ A := by
  have hsub : C.neighborFinset x ⊆ ((Finset.range q).filter fun a => mem (St G e q x) a = true).image e := by
    intro z hz
    have hzQ : z ∈ Qset e q := by
      by_contra hn
      exact H.no_out hc hx ((mem_neighborFinset _ _ _).1 hz)
        (fun a ha h => hn (mem_image.2 ⟨a, mem_range.2 ha, h.symm⟩))
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hzQ
    have ha' := mem_range.1 ha
    have hadj : G.Adj x (e a) := H.sc.1 ((mem_neighborFinset _ _ _).1 hz)
    exact mem_image.2 ⟨a, mem_filter.2 ⟨ha, (mem_St x a).2 ⟨ha', hadj⟩⟩, rfl⟩
  have h1 := card_le_card hsub
  have h2 := card_image_le (s := (Finset.range q).filter fun a => mem (St G e q x) a = true) (f := e)
  have h3 : ((Finset.range q).filter fun a => mem (St G e q x) a = true).card = popc q (St G e q x) := by
    rw [popc_sum, card_filter]
  have hS := H.St_in_Lf hc hx
  simp only [qhCert, Bool.and_eq_true] at hc
  have h4 : popc q (St G e q x) ≤ A := of_decide_eq_true (List.all_eq_true.1 hc.2 _ hS)
  omega

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [DecidableRel C.Adj] in
theorem HQ.relabel (H : HQ G C e q cq) (τ : Nat → Nat) (hτ : ∀ a < q, τ a < q)
    (hinj : ∀ a < q, ∀ b < q, τ a = τ b → a = b) (L : List (Nat × Nat))
    (hL : ∀ a < q, ∀ b < q, adjQ L a b = adjQ cq (τ a) (τ b)) (hLl : ∀ p ∈ L, p.1 < q ∧ p.2 < q) :
    HQ G C (fun a => e (τ a)) q L :=
  ⟨H.sc, H.free, fun a ha b hb h => hinj a ha b hb (H.einj _ (hτ a ha) _ (hτ b hb) h),
    fun a ha b hb h => H.cQ _ (hτ a ha) _ (hτ b hb) (by rw [← hL a ha b hb]; exact h), hLl⟩

/-- a 7-vertex QH core c with bound A: every vertex outside a Q ⊇ c has C-degree ≤ A -/
def CoreQ (A c : Nat) : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (G C : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel C.Adj]
    (e : Nat → V), HQ G C e 7 (cqOf c) → ∀ x, (∀ a < 7, x ≠ e a) → (C.neighborFinset x).card ≤ A

theorem CoreQ.ofCert {A A' c : Nat} {pw : List (List Nat)} {Lf : List Nat} (hc : qhCert 7 (cqOf c) pw Lf A' = true)
    (hA : A' ≤ A) : CoreQ.{u} A c := by
  intro V _ _ G C _ _ e H x hx
  exact (H.deg hc hx).trans hA

theorem CoreQ.relabel {A c0 c : Nat} (h : CoreQ.{u} A c0) (τ : List Nat) (hok : relabOK 7 τ (cqOf c0) (cqOf c) = true) :
    CoreQ.{u} A c := by
  intro V _ _ G C _ _ e H x hx
  obtain ⟨h1, h2, h3, h4⟩ := relabOK_spec hok
  exact h V G C (fun a => e (τ.getD a 0)) (H.relabel (fun a => τ.getD a 0) h1 h2 _ h3 h4) x
    (fun a ha => hx _ (h1 a ha))

/-- from a Q-list tree root and QH cores: either every vertex outside Q has C-degree ≤ A, or a relabelling of Q has a
survivor mask -/
theorem coreQ_close {E A : Nat} {cores survs : List Nat} (hroot : PQ E cores survs 0 0)
    (hcores : ∀ c ∈ cores, CoreQ.{u} A c) {V : Type u} [Fintype V] [DecidableEq V] {G C : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel C.Adj] {e : Nat → V} (hsc : SC G C) (hfree : ¬ cycleGraph 8 ⊑ G)
    (einj : ∀ a < 7, ∀ b < 7, e a = e b → a = b) (hE : popc 21 (qmOf C e) = E) :
    (∀ x, (∀ a < 7, x ≠ e a) → (C.neighborFinset x).card ≤ A) ∨
    ∃ τ : Nat → Nat, (∀ a < 7, τ a < 7) ∧ (∀ a < 7, ∀ b < 7, τ a = τ b → a = b) ∧
      qmOf C (fun a => e (τ a)) ∈ survs := by
  obtain ⟨τ, hτ, hinj, hs⟩ := exists_sorted C e
  have hp := popc_qmOf_perm (C := C) (e := e) τ hτ hinj
  rcases hroot (qmOf C fun a => e (τ a)) (maskOf_lt _ _) (fun p hp => absurd hp (Nat.not_lt_zero _))
    (hp.trans hE) hs with ⟨c, hc, hsub⟩ | hsv
  · left
    intro x hx
    have hmem : cores.getD c 0 ∈ cores := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc]; exact List.getElem_mem hc
    refine hcores _ hmem V G C (fun a => e (τ a)) ⟨hsc, hfree,
      fun a ha b hb h => hinj a ha b hb (einj _ (hτ a ha) _ (hτ b hb) h), fun a ha b hb h => ?_, cqOf_lt _⟩ x
      (fun a ha => hx _ (hτ a ha))
    exact (cQ_qmOf (C := C) (e := fun a => e (τ a)) a b ha hb).2 (adjQ_cqOf_sub hsub a b h)
  · exact Or.inr ⟨τ, hτ, hinj, hsv⟩

end K4D9P
end
