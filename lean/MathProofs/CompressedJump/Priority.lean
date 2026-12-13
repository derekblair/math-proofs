import MathProofs.CompressedJump.Basic

/-!
# Exchange of two minimal labels

This module is about distinct labels, with greater numerical rank preferred.
The local exchange condition only involves the order and ranks. It does not
refer to an optimum or to any greedy output.
-/

namespace CompressedJump
namespace Priority

variable {α : Type*} [PartialOrder α]

def Available (a : α) (w : List α) := a ∈ w ∧ ∀ x ∈ w, ¬ x < a

theorem available_head {x : α} {s : List α} (h : Legal (x :: s)) : Available x (x :: s) := by
  refine ⟨by simp, fun y hy => ?_⟩
  rcases List.mem_cons.mp hy with rfl | hy
  · exact lt_irrefl _
  · exact (legal_cons.mp h).1 _ hy

/-- A higher-ranked minimum must have a sufficiently high private
successor whenever the other minimum has one. -/
structure Ranking (r : α → Nat) (w : List α) : Prop where
  reverse : ∀ x ∈ w, ∀ y ∈ w, x < y → r y < r x
  exchange : ∀ a ∈ w, ∀ b ∈ w, ∀ z ∈ w, ¬ a ≤ b → ¬ b ≤ a →
    r b ≤ r a → b < z → ¬ a ≤ z →
    ∃ c ∈ w, a < c ∧ ¬ b ≤ c ∧ r z ≤ r c

variable {r : α → Nat}

theorem Ranking.perm {w v : List α} (hr : Ranking r w) (e : v.Perm w) :
    Ranking r v where
  reverse x hx y hy := hr.reverse x (e.subset hx) y (e.subset hy)
  exchange a ha b hb z hz ab ba rank bz az := by
    obtain ⟨c,hc,h⟩ := hr.exchange a (e.subset ha) b (e.subset hb) z (e.subset hz) ab ba rank bz az
    exact ⟨c,e.symm.subset hc,h⟩

theorem Ranking.tail {x : α} {s : List α} (hr : Ranking r (x :: s))
    (h : Legal (x :: s)) : Ranking r s where
  reverse a ha b hb :=
    hr.reverse a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)
  exchange a ha b hb z hz ab ba rank bz az := by
    obtain ⟨c,hc,ac,g⟩ := hr.exchange a (List.mem_cons_of_mem _ ha) b
      (List.mem_cons_of_mem _ hb) z (List.mem_cons_of_mem _ hz) ab ba rank bz az
    exact ⟨c, (List.mem_cons.mp hc).resolve_left
      (fun eq => (legal_cons.mp h).1 a ha (eq ▸ ac)), ac, g⟩

open scoped Classical in
theorem Ranking.minimal_above {s : List α} (hr : Ranking r s) (c : α) (hc : c ∈ s) :
    ∃ d, Available d s ∧ d ≤ c ∧ r c ≤ r d := by
  classical
  by_cases h : ∀ d ∈ s, ¬ d < c
  · exact ⟨c, ⟨hc,h⟩, le_rfl, le_rfl⟩
  push Not at h
  obtain ⟨d, hd, lt⟩ := h
  have rd := hr.reverse d hd c hc lt
  obtain ⟨z,hz,zd,rz⟩ := hr.minimal_above d hd
  exact ⟨z,hz,zd.trans lt.le,rd.le.trans rz⟩
termination_by (s.filter fun x => decide (x < c)).length
decreasing_by
  classical
  have sub : (s.filter fun x => decide (x < d)).Sublist
      (s.filter fun x => decide (x < c)) :=
    List.sublist_filter_iff.mpr ⟨_, List.filter_sublist, (List.filter_eq_self.mpr (by
      intro x hx
      exact decide_eq_true (lt_trans (of_decide_eq_true (List.mem_filter.mp hx).2) lt))).symm⟩
  apply Nat.lt_of_le_of_ne sub.length_le
  intro eq
  have hd' : d ∈ s.filter (fun x => decide (x < c)) := by simp [hd, lt]
  rw [← sub.eq_of_length eq] at hd'
  simp at hd'

variable [DecidableLE α]

def Yank (r : α → Nat) (w : List α) : Prop :=
  ∀ a, Available a w → (∀ z ∈ w.head?, r z ≤ r a) →
    ∃ u, Legal (a :: u) ∧ (a :: u).Perm w ∧ jumps w ≤ jumps (a :: u)

/-- Exchange the heads. The sole possible loss occurs at the right
neighbor z of a. In this case raise a private successor, or one of its
predecessors in the remaining word, by the smaller exchange theorem. -/
theorem fix_tail (a b : α) (v : List α) (h : Legal (b :: a :: v))
    (nd : (b :: a :: v).Nodup) (hr : Ranking r (b :: a :: v))
    (ab : ¬ a ≤ b) (ba : ¬ b ≤ a) (rank : r b ≤ r a) (ih : Yank r v) :
    ∃ u, Legal (b :: u) ∧ u.Perm v ∧ score (some a) v ≤ score (some b) u := by
  have bv : Legal (b :: v) := h.sub (List.Sublist.cons_cons b (.cons a (List.Sublist.refl _)))
  cases v with
  | nil => exact ⟨[],bv,.rfl,le_rfl⟩
  | cons z v =>
    by_cases gain : edge (some a) z ≤ edge (some b) z
    · exact ⟨z :: v,bv,.rfl,Nat.add_le_add_right gain _⟩
    have bz : b ≤ z := by
      by_contra hn
      exact gain (by simpa [edge, hn] using edge_le (some a) z)
    have az : ¬ a ≤ z := by
      intro ha
      exact gain (by simp [edge, ha])
    have ne : b ≠ z := fun he => (List.nodup_cons.mp nd).1 (by simp [he])
    obtain ⟨c,hc,ac,bc,rc⟩ := hr.exchange a (by simp) b (by simp) z (by simp)
      ab ba rank (lt_of_le_of_ne bz ne) az
    have mem : c ∈ z :: v := by
      rcases List.mem_cons.mp hc with eq | hc
      · exact (bc eq.ge).elim
      exact (List.mem_cons.mp hc).resolve_left ac.ne'
    have hr' := (hr.tail h).tail (legal_cons.mp h).2
    obtain ⟨d,hd,dc,rd⟩ := hr'.minimal_above c mem
    have bd : ¬ b ≤ d := fun hbd => bc (hbd.trans dc)
    obtain ⟨u,hu,eu,su⟩ := ih d hd (by simpa using rc.trans rd)
    refine ⟨d :: u,legal_prepend bv eu hu,eu,?_⟩
    simpa [jumps, edge, az, bd] using su

/-- Walk over high-priority labels that can remain on either side of the
exchange. The first low-priority head is replaced by a via induction. -/
theorem shift (r : α → Nat) (n : Nat)
    (ih : ∀ w : List α, w.length ≤ n → Legal w → w.Nodup → Ranking r w → Yank r w)
    (a b : α) (ab : ¬ a ≤ b) (ba : ¬ b ≤ a) (rank : r b ≤ r a)
    (s : List α) (len : s.length ≤ n) (h : Legal (b :: s)) (nd : (b :: s).Nodup)
    (hr : Ranking r (b :: s)) (ha : Available a s)
    (p q : α) (pa : ¬ p ≤ a) (qb : ¬ q ≤ b) (pq : p = q ∨ q = a) :
    ∃ t, Legal t ∧ (a :: t).Perm (b :: s) ∧ score (some p) s ≤ score (some q) t := by
  classical
  induction s generalizing p q with
  | nil => simp [Available] at ha
  | cons x s rec =>
    have hs := (legal_cons.mp h).2
    have ns := (List.nodup_cons.mp nd).2
    by_cases low : r x ≤ r a
    · obtain ⟨v,hv,ev,sv⟩ := ih _ len hs ns (hr.tail h) a ha (by simpa using low)
      have hb := legal_prepend h ev hv
      have e := ev.cons b
      have hv' := (legal_cons.mp hv).2
      have nv := (List.nodup_cons.mp (ev.nodup_iff.mpr ns)).2
      have rv := ((hr.tail h).perm ev).tail hv
      have lv : v.length ≤ n := by
        have et := ev.length_eq
        simp only [List.length_cons] at et len
        omega
      obtain ⟨u,hu,eu,su⟩ := fix_tail a b v hb (e.nodup_iff.mpr nd)
        (hr.perm e) ab ba rank (ih v lv hv' nv rv)
      refine ⟨b :: u,hu, (List.Perm.swap' b a eu).trans e,?_⟩
      have eq : edge (some q) b = 1 := by simp [edge, qb]
      have le := edge_le (some p) x
      simp only [jumps, score_cons, show ∀ y : α, edge none y = 0 from fun _ => rfl] at sv
      rw [score_cons, score_cons, eq]
      omega
    · have ne : a ≠ x := by intro eq; subst x; exact low le_rfl
      have ma := (List.mem_cons.mp ha.1).resolve_left ne
      have ax : ¬ a ≤ x := fun le => (legal_cons.mp hs).1 a ma (lt_of_le_of_ne le ne)
      have xa : ¬ x ≤ a := fun le => ha.2 x (by simp) (lt_of_le_of_ne le ne.symm)
      have bx : ¬ b ≤ x := by
        intro le
        have nb : b ≠ x := fun eq => (List.nodup_cons.mp nd).1 (by simp [eq])
        have := hr.reverse b (by simp) x (by simp) (lt_of_le_of_ne le nb)
        omega
      have xb : ¬ x ≤ b := fun le => (legal_cons.mp h).1 x (by simp) (lt_of_le_not_ge le bx)
      have sub : Legal (b :: s) :=
        h.sub (List.Sublist.cons_cons _ (List.Sublist.cons _ (List.Sublist.refl _)))
      have flip : Legal (x :: b :: s) := by
        refine legal_cons.mpr ⟨?_,sub⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact fun lt => bx lt.le
        · exact (legal_cons.mp hs).1 _ hy
      have es : (x :: b :: s).Perm (b :: x :: s) := .swap _ _ _
      have nd' := (List.nodup_cons.mp (es.nodup_iff.mpr nd)).2
      obtain ⟨t,ht,et,st⟩ := rec (by simp only [List.length_cons] at len; omega)
        sub nd' ((hr.perm es).tail flip)
        ⟨ma,fun y hy => ha.2 y (List.mem_cons_of_mem _ hy)⟩ x x xa xb (.inl rfl)
      have ht' : Legal (x :: t) := by
        apply legal_cons.mpr
        refine ⟨fun y hy => (legal_cons.mp flip).1 y ?_,ht⟩
        exact et.subset (List.mem_cons_of_mem _ hy)
      have ep : edge (some p) x ≤ edge (some q) x := by
        rcases pq with rfl | rfl
        · exact le_rfl
        · simpa [edge, ax] using edge_le (some p) x
      exact ⟨x :: t,ht', ((List.Perm.swap x a t).trans (et.cons x)).trans es,
        Nat.add_le_add ep st⟩

/-- Lexicographic exchange for arbitrary finite sets of distinct labels. -/
theorem yank (r : α → Nat) (w : List α) (h : Legal w) (nd : w.Nodup)
    (hr : Ranking r w) : Yank r w := by
  classical
  generalize hn : w.length = n
  induction n using Nat.strong_induction_on generalizing w with
  | h n ih =>
    intro a ha rank
    cases w with
    | nil => simp [Available] at ha
    | cons b s =>
      by_cases eq : a = b
      · subst a; exact ⟨s,h,.rfl,le_rfl⟩
      have ma := (List.mem_cons.mp ha.1).resolve_left eq
      have ab : ¬ a ≤ b := fun le => (legal_cons.mp h).1 a ma (lt_of_le_of_ne le eq)
      have ba : ¬ b ≤ a := fun le => ha.2 b (by simp) (lt_of_le_of_ne le (Ne.symm eq))
      have smaller (u : List α) (hl : u.length ≤ s.length) (hu : Legal u) (nu : u.Nodup)
          (ru : Ranking r u) : Yank r u :=
        ih u.length (by simp only [List.length_cons] at hn; omega) u hu nu ru rfl
      obtain ⟨t,ht,et,st⟩ := shift r s.length smaller a b ab ba (by simpa using rank)
        s le_rfl h nd hr ⟨ma, fun y hy => ha.2 y (List.mem_cons_of_mem _ hy)⟩
        b a ba ab (.inr rfl)
      exact ⟨t,legal_cons.mpr ⟨fun y hy => ha.2 y
        (et.subset (List.mem_cons_of_mem _ hy)),ht⟩,et,by simpa [jumps, edge] using st⟩

end Priority
end CompressedJump
