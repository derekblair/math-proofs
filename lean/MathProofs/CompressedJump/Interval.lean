import MathProofs.CompressedJump.Basic

/-!
# Interpolation with a fixed left boundary

The two possible orders of adjacent minimal types can differ by two jumps.
The repair below consumes one more letter at every recursive call. The
interval proof then compares the two classes of words with prescribed head.
-/
namespace CompressedJump
variable {α : Type*} [PartialOrder α] [DecidableLE α]

omit [DecidableLE α] in
theorem flip_legal {x y : α} {r : List α} (h : Legal (x :: y :: r))
    (xy : ¬ x ≤ y) : Legal (y :: x :: r) := by
  obtain ⟨hx, h'⟩ := legal_cons.mp h
  obtain ⟨hy, hr⟩ := legal_cons.mp h'
  refine legal_cons.mpr ⟨?_, legal_cons.mpr ⟨fun z hz => hx z (List.mem_cons_of_mem _ hz), hr⟩⟩
  intro z hz
  rcases List.mem_cons.mp hz with rfl | hz
  · exact fun lt => xy lt.le
  · exact hy _ hz

/-- With predecessor p, x jumps and z does not. Insert the incomparable
pair at cost one relative to the tail read from z. -/
theorem repair (r : List α) (p x z : α) (h : Legal (x :: z :: r))
    (px : ¬ p ≤ x) (pz : p ≤ z) (xz : ¬ x ≤ z) :
    ∃ v, Legal v ∧ v.Perm (x :: z :: r) ∧
      score (some p) v = 1 + score (some z) r := by
  induction r generalizing p x z with
  | nil =>
    have zx : ¬ z ≤ x := fun hzx => px (pz.trans hzx)
    exact ⟨[z,x], flip_legal h xz, List.Perm.swap _ _ _, by simp [edge, pz, zx]⟩
  | cons a r ih =>
    have zx : ¬ z ≤ x := fun hzx => px (pz.trans hzx)
    have hf := flip_legal h xz
    by_cases eq : edge (some x) a = edge (some z) a
    · refine ⟨z :: x :: a :: r, hf, List.Perm.swap _ _ _, ?_⟩
      simp only [score_cons, eq]
      simp [edge, pz, zx]
    by_cases xa : x ≤ a
    · have za : ¬ z ≤ a := fun ha => eq (by simp [edge, xa, ha])
      obtain ⟨w, hw, ew, sw⟩ := ih x z a (legal_cons.mp h).2 xz xa za
      refine ⟨x :: w, legal_prepend h ew hw, ew.cons x, ?_⟩
      rw [score_cons, sw, score_cons]
      simp [edge, px, za]
    · have za : z ≤ a := by
        by_contra hn
        exact eq (by simp [edge, xa, hn])
      obtain ⟨w, hw, ew, sw⟩ := ih z x a (legal_cons.mp hf).2 zx za xa
      refine ⟨z :: w, legal_prepend hf ew hw, (ew.cons z).trans (.swap _ _ _), ?_⟩
      rw [score_cons, sw, score_cons]
      simp [edge, pz, za]

/-- If the swap strides strictly across an integer, it has changed both
outer edges from bumps to jumps. The repaired word realizes that integer. -/
theorem bridge {x y : α} {r : List α} (p : Option α) (t : Nat)
    (h : Legal (y :: x :: r)) (xy : ¬ x ≤ y) (yx : ¬ y ≤ x)
    (lo : score p (x :: y :: r) < t) (hi : t < score p (y :: x :: r)) :
    ∃ v, Legal v ∧ v.Perm (x :: y :: r) ∧ score p v = t := by
  have e1 : edge (some x) y = 1 := by simp [edge, xy]
  have e2 : edge (some y) x = 1 := by simp [edge, yx]
  have ep := edge_le p y
  cases r with
  | nil =>
    simp only [score_cons, e1, e2, score_nil] at lo hi
    omega
  | cons z r =>
    simp only [score_cons, e1, e2] at lo hi
    have ex := edge_le (some x) z
    have xz : ¬ x ≤ z := by
      intro hx
      have ez : edge (some x) z = 0 := by simp [edge, hx]
      omega
    have yz : y ≤ z := by
      by_contra hy
      have ez : edge (some y) z = 1 := by simp [edge, hy]
      omega
    obtain ⟨w, hw, ew, sw⟩ := repair r y x z (legal_cons.mp h).2 yx yz xz
    refine ⟨y :: w, legal_prepend h ew hw, (ew.cons y).trans (.swap _ _ _), ?_⟩
    rw [score_cons, sw]
    omega

variable [DecidableEq α]

/-- Every intermediate score occurs, even with an incoming edge. Both
endpoints may repeat letters. No maximality hypothesis is required. -/
theorem interval (u v : List α) (p : Option α) (t : Nat)
    (hu : Legal u) (hv : Legal v) (e : u.Perm v)
    (lo : score p u ≤ t) (hi : t ≤ score p v) :
    ∃ w, Legal w ∧ w.Perm u ∧ score p w = t := by
  generalize hn : u.length = n
  induction n generalizing u v p t with
  | zero =>
    have eu := List.eq_nil_of_length_eq_zero hn
    subst u
    have ev := List.eq_nil_of_length_eq_zero e.length_eq.symm
    subst v
    exact ⟨[], legal_nil, .rfl, Nat.le_antisymm lo hi⟩
  | succ n ih =>
    have same (a : α) (s r : List α) (hs : Legal (a :: s)) (hr : Legal (a :: r))
        (er : s.Perm r) (len : s.length = n)
        (l : score p (a :: s) ≤ t) (g : t ≤ score p (a :: r)) :
        ∃ w, Legal w ∧ w.Perm (a :: s) ∧ score p w = t := by
      rw [score_cons] at l g
      obtain ⟨w, hw, ew, sw⟩ := ih s r (some a) (t - edge p a)
        (legal_cons.mp hs).2 (legal_cons.mp hr).2 er (by omega) (by omega) len
      exact ⟨a :: w, legal_prepend hs ew hw, ew.cons a, by rw [score_cons]; omega⟩
    cases u with
    | nil => simp at hn
    | cons x xs =>
      have len : xs.length = n := Nat.succ.inj hn
      cases v with
      | nil => simp at e
      | cons y ys =>
        by_cases eq : x = y
        · subst y
          exact same x xs ys hu hv e.cons_inv len lo hi
        have mx : x ∈ ys := (List.mem_cons.mp (e.subset (by simp))).resolve_left eq
        have my : y ∈ xs := (List.mem_cons.mp (e.symm.subset (by simp))).resolve_left (Ne.symm eq)
        have xy : ¬ x ≤ y := fun he => (legal_cons.mp hv).1 x mx (lt_of_le_of_ne he eq)
        have yx : ¬ y ≤ x := fun he =>
          (legal_cons.mp hu).1 y my (lt_of_le_of_ne he (Ne.symm eq))
        let r := xs.erase y
        have es : xs.Perm (y :: r) := List.perm_cons_erase my
        have er : (x :: r).Perm ys :=
          ((List.Perm.swap x y r).trans ((es.symm.cons x).trans e)).cons_inv
        have hrs : Legal (x :: r) :=
          hu.sub
            (List.Sublist.cons_cons x List.erase_sublist)
        have hyx := legal_prepend hv er hrs
        have hxy := flip_legal hyx yx
        by_cases a : t ≤ score p (x :: y :: r)
        · exact same x xs (y :: r) hu hxy es len lo a
        by_cases b : score p (y :: x :: r) ≤ t
        · have perm := (List.Perm.swap x y r).trans (es.symm.cons x)
          have size := Nat.succ.inj (perm.length_eq.trans hn)
          obtain ⟨w, hw, ew, sw⟩ := same y (x :: r) ys hyx hv er size b hi
          exact ⟨w, hw, ew.trans perm, sw⟩
        obtain ⟨w, hw, ew, sw⟩ := bridge p t hyx xy yx (by omega) (by omega)
        exact ⟨w, hw, ew.trans (es.symm.cons x), sw⟩

theorem support_interval {L : α → Nat} {u v : List α} (hu : Fits L u) (hv : Fits L v)
    (t : Nat) (lo : jumps u ≤ t) (hi : t ≤ jumps v) :
    ∃ w, Fits L w ∧ jumps w = t := by
  have e : u.Perm v := List.perm_iff_count.mpr fun a => (hu.2 a).trans (hv.2 a).symm
  obtain ⟨w, hw, ew, sw⟩ := interval u v none t hu.1 hv.1 e lo hi
  exact ⟨w, ⟨hw, fun a => (ew.count_eq a).trans (hu.2 a)⟩, sw⟩

end CompressedJump
