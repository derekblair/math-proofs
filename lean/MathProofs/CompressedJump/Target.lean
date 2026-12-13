import MathProofs.CompressedJump.Interval
import MathProofs.CompressedJump.Power

/-! # A high prefix and a short exact-target suffix -/

namespace CompressedJump
variable {α : Type*} [PartialOrder α] [DecidableLE α]

/-- An incoming edge contributes at most one. Hence every partial score is
attained at a prefix boundary. -/
theorem score_cut (p : Option α) (w : List α) (k : Nat) (h : k ≤ score p w) :
    ∃ u v, w = u ++ v ∧ score p u = k := by
  induction w generalizing p k with
  | nil => exact ⟨[], [], rfl, Nat.eq_zero_of_le_zero h |>.symm⟩
  | cons x xs ih =>
    by_cases hk : k = 0
    · exact ⟨[], x :: xs, rfl, hk.symm⟩
    rw [score_cons] at h
    have := edge_le p x
    obtain ⟨u,v,he,hs⟩ := ih (some x) (k - edge p x) (by omega)
    exact ⟨x :: u, v, by rw [he]; rfl, by rw [score_cons, hs]; omega⟩

variable [DecidableEq α]

/-- A change that costs no jump must exhaust its first type. In particular
a suffix of score t needs at most t plus the number of types many runs. -/
theorem run_bound {w : List α} (h : Legal w) :
    ∃ c : Code α, Narrow 1 c ∧ c.length ≤ jumps w + w.dedup.length ∧ decode c = w := by
  suffices aux : ∀ (u : List α) (a : α), Legal (a :: u) →
      ∃ (n : Nat) (c : Code α), Narrow 1 c ∧
        c.length + 1 ≤ jumps (a :: u) + (a :: u).dedup.length ∧
        copies [a] (n+1) ++ decode c = a :: u by
    cases w with
    | nil => exact ⟨[], by simp [Narrow], by simp, rfl⟩
    | cons a u =>
      obtain ⟨n,c,hn,hc,he⟩ := aux u a h
      exact ⟨([a],n+1) :: c, narrow_cons.mpr ⟨by simp, hn⟩, hc, he⟩
  intro u
  induction u with
  | nil =>
    intro a _
    exact ⟨0, [], by simp [Narrow], by simp, rfl⟩
  | cons b u ih =>
    intro a ha
    obtain ⟨n,c,hn,hc,he⟩ := ih b (legal_cons.mp ha).2
    by_cases eq : a = b
    · subst a
      refine ⟨n+1, c, hn, ?_, ?_⟩
      · rw [List.dedup_cons_of_mem (by simp)]
        simpa [jumps, edge] using hc
      · rw [copies_front [b] (n+1), List.append_assoc, he]; rfl
    · refine ⟨0, ([b],n+1) :: c, narrow_cons.mpr ⟨by simp, hn⟩, ?_, ?_⟩
      · simp only [List.length_cons, jumps, score_cons] at hc ⊢
        by_cases ab : a ≤ b
        · have out : a ∉ b :: u := by
            intro hm
            have ham := (List.mem_cons.mp hm).resolve_left eq
            exact (legal_cons.mp (legal_cons.mp ha).2).1 a ham (lt_of_le_of_ne ab eq)
          rw [List.dedup_cons_of_notMem out, List.length_cons]
          simp only [edge, ite_eq_left ab] at hc ⊢
          omega
        · have size : (b :: u).dedup.length ≤ (a :: b :: u).dedup.length := by
            apply (List.nodup_dedup _).length_le_of_subset
            intro x hx
            exact List.mem_dedup.mpr (List.mem_cons_of_mem _ (List.mem_dedup.mp hx))
          simp only [edge, ite_eq_right ab] at hc ⊢
          omega
      · rw [decode_cons, he]; rfl

omit [PartialOrder α] [DecidableLE α] in
theorem type_bound {u v : List α} (h : u ⊆ v) : u.dedup.length ≤ v.dedup.length :=
  (List.nodup_dedup _).length_le_of_subset fun _ hx =>
    List.mem_dedup.mpr (h (List.mem_dedup.mp hx))

/-- Once the remaining target is q, any grouped order of the remaining
types is a low enough bracket. For targets below q, use the supplied low
order. This argument cuts the high word just once. -/
theorem short_suffix (l h : List α) (t q : Nat) (hl : Legal l) (hh : Legal h)
    (e : l.Perm h) (lo : jumps l ≤ t) (hi : t ≤ jumps h) (size : h.dedup.length ≤ q) :
    ∃ (u v : List α) (s : Code α), h = u ++ v ∧ Narrow 1 s ∧ s.length ≤ 2*q ∧
      Legal (u ++ decode s) ∧ (u ++ decode s).Perm h ∧ jumps (u ++ decode s) = t := by
  have reduce (u v w : List α) (he : h = u ++ v) (hw : Legal w) (ew : w.Perm v)
      (sw : jumps (u ++ w) = t) (bound : jumps w ≤ q) :
      ∃ s : Code α, Narrow 1 s ∧ s.length ≤ 2*q ∧
        Legal (u ++ decode s) ∧ (u ++ decode s).Perm h ∧ jumps (u ++ decode s) = t := by
    obtain ⟨s,hs,le,es⟩ := run_bound hw
    have sz := type_bound (v := h) (u := w) (by
      rw [he]; exact fun _ hx => List.mem_append_right _ (ew.subset hx))
    rw [he] at hh
    obtain ⟨h1,_,h3⟩ := legal_append.mp hh
    refine ⟨s, hs, by omega, ?_⟩
    rw [es, he]
    exact ⟨legal_append.mpr ⟨h1, hw, fun x hx y hy => h3 x hx y (ew.subset hy)⟩,
      ew.append_left u, sw⟩
  by_cases small : t ≤ q
  · obtain ⟨w,hw,ew,sw⟩ := interval l h none t hl hh e lo hi
    obtain ⟨s,hs⟩ := reduce [] h w rfl hw (ew.trans e) sw (sw.le.trans small)
    exact ⟨[], h, s, rfl, hs⟩
  obtain ⟨u,v,he,cut⟩ := score_cut none h (t-q) (by unfold jumps at hi; omega)
  have hv : Legal v := (legal_append.mp (he ▸ hh : Legal (u ++ v))).2.1
  have sz := type_bound (v := h) (u := v) (by rw [he]; exact List.subset_append_right _ _)
  obtain ⟨g,hg,eg,sg⟩ := grouped hv (last none u)
  unfold jumps at hi
  rw [he, score_append] at hi
  obtain ⟨w,hw,ew,sw⟩ := interval g v (last none u) q hg hv eg (by omega) (by omega)
  obtain ⟨s,hs⟩ := reduce u v w he hw (ew.trans eg)
    (by unfold jumps; rw [score_append, sw]; omega) ((jumps_le _ _).trans sw.le)
  exact ⟨u, v, s, he, hs⟩

/-- Transfer any high code to an exact witness with at most one extra
prefix factor and 2q extra constant powers. The supplied low word need
not itself be compressed. -/
theorem target_code {L : α → Nat} (l : List α) (c : Code α) (t q b : Nat)
    (hl : Fits L l) (hh : Fits L (decode c)) (lo : jumps l ≤ t) (hi : t ≤ scan none c)
    (size : (decode c).dedup.length ≤ q) (hb : 1 ≤ b) (hn : Narrow b c) :
    ∃ d : Code α, Narrow b d ∧ d.length ≤ c.length + 1 + 2*q ∧
      Fits L (decode d) ∧ scan none d = t := by
  rw [scan_eq] at hi
  have e := List.perm_iff_count.mpr (fun a => (hl.2 a).trans (hh.2 a).symm)
  obtain ⟨u,v,s,he,hs,sl,hw,ew,sw⟩ :=
    short_suffix l (decode c) t q hl.1 hh.1 e lo hi size
  obtain ⟨p,hp,pl,ep⟩ := split_code c hn he
  refine ⟨p ++ s, narrow_append hp (fun f hf => (hs f hf).trans hb),
    by rw [List.length_append]; omega, ?_⟩
  rw [scan_eq, decode_append, ep]
  exact ⟨⟨hw, fun a => (ew.count_eq a).trans (hh.2 a)⟩, sw⟩

theorem quotient_target {L : α → Nat} (pos : ∀ x, 0 < L x) (u : List α) (c : Code α)
    (t b : Nat) (hu : Legal u) (nd : u.Nodup) (all : ∀ x, x ∈ u)
    (lo : jumps u ≤ t) (hi : t ≤ scan none c) (hc : Fits L (decode c))
    (hb : 1 ≤ b) (hn : Narrow b c) :
    ∃ d : Code α, Narrow b d ∧ d.length ≤ c.length + 1 + 2*u.length ∧
      Fits L (decode d) ∧ scan none d = t := by
  obtain ⟨l,hl,sl⟩ := (minimum_iff L pos t).mpr ⟨u, hu, nd, all, lo⟩
  exact target_code l c t u.length b hl hc sl hi
    ((List.nodup_dedup _).length_le_of_subset (fun x _ => all x)) hb hn

end CompressedJump
