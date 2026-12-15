import MathProofs.Kirkman27.Colour

namespace Kirkman27.Chart

open Rotational

def back (k : Nat) := (13-k)%13

set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem rotationTable : allBelow (fun p => !pair p ||
    ((label p == 48) == (small p%13 == large p%13)) &&
    allBelow (fun k =>
      pair (shifted k p) && shifted (back k) (shifted k p) == p &&
      shifted k (shifted (back k) p) == p) 13) 832 = true := by decide +kernel

theorem rot {p : Nat} (hp : pair p = true) :
    (label p = 48 ↔ small p%13 = large p%13) ∧
    ∀ k, k < 13 → (pair (shifted k p) = true ∧ shifted (back k) (shifted k p) = p) ∧
      shifted k (shifted (back k) p) = p := by
  have v : p < 832 := by
    have x := of_decide_eq_true (Bool.and_eq_true_iff.mp hp).1
    have y := of_decide_eq_true (Bool.and_eq_true_iff.mp hp).2
    unfold small large at *
    omega
  have e := allBelow_get rotationTable p v
  simp only [hp,Bool.not_true,Bool.false_or,Bool.and_eq_true,beq_iff_eq] at e
  refine ⟨?_,fun k hk => ?_⟩
  · have eq := e.1
    rw [← beq_iff_eq,← beq_iff_eq (a := small p % 13),eq]
  · simpa only [Bool.and_eq_true,beq_iff_eq] using allBelow_get e.2 k hk

theorem bounds {p : Nat} (hp : pair p = true) : small p < large p ∧ large p < 26 :=
  ⟨of_decide_eq_true (Bool.and_eq_true_iff.mp hp).1,
    of_decide_eq_true (Bool.and_eq_true_iff.mp hp).2⟩

variable {D : Design} (Q : Chart D)

def colour (p : Nat) := D.role (Q.pt (small p)) (Q.pt (large p))

theorem equiv {p k : Nat} (hp : pair p = true) (hk : k < 13) :
    Q.colour (shifted k p) = Q.cl k ↔ Q.colour p = Q.cl 0 := by
  obtain ⟨lt,vy⟩ := bounds hp
  have vx := Nat.lt_trans lt vy
  have aux (x : Nat) (hx : x < 26) : shift k x = 13*(x/13)+(x+k)%13 := by
    simp [shift,show x ≠ 26 by omega]
  have h := Q.equivariant k _ _ hk vx vy (Nat.ne_of_lt lt)
  rw [← aux _ vx,← aux _ vy] at h
  have a := aux _ vx
  have b := aux _ vy
  have u : shift k (small p) < 26 := by omega
  have v : shift k (large p) < 26 := by omega
  have sorted (x y : Nat) (hy : y < 26) :
      Q.colour (key x y) = D.role (Q.pt x) (Q.pt y) := by
    have s : small (key x y) = x := by unfold small key; omega
    have l : large (key x y) = y := by unfold large key; omega
    rw [colour,s,l]
  simp only [shifted]
  rcases Nat.le_total (shift k (small p)) (shift k (large p)) with l|l
  · rw [Nat.min_eq_left l,Nat.max_eq_right l,sorted _ _ v]
    exact h
  · rw [Nat.min_eq_right l,Nat.max_eq_left l,sorted _ _ u,D.symm]
    exact h

theorem baseEdge {p : Nat} (hp : pair p = true) (nd : label p ≠ 48)
    (hc : Q.colour p = Q.cl 0) :
    ∃ t, Q.firstClass t ∧ ∃ a, a < 3 ∧ side t a = p := by
  obtain ⟨lt,vy⟩ := bounds hp
  have vx := Nat.lt_trans lt vy
  have ex : residual (small p) = true := by
    rw [residual,Bool.and_eq_true,bne_iff_ne]
    refine ⟨decide_eq_true vx,fun e => nd ((rot hp).1.mpr ?_)⟩
    have f := (Q.infinity vx).mpr e
    have g := Q.together (by omega) (by decide) (by omega)
      (by omega) (Nat.ne_of_lt lt) (by omega) (Q.symmetry f) hc
    exact e.trans ((Q.infinity vy).mp g).symm
  obtain ⟨t,ht,m⟩ := Q.rowThrough ex
  have n := Q.contains ht m (Nat.lt_trans vy (by decide)) (Nat.ne_of_lt lt) hc
  obtain ⟨a,ha,e⟩ := exists_side ht.1 m n lt
  have eq : key (small p) (large p) = p := by unfold key small large; omega
  exact ⟨t,ht,a,ha,e.trans eq⟩

theorem suitable : First Q.firstClass := by
  constructor
  · exact fun _ h => h.1
  · intro x hx
    obtain ⟨t,h,m⟩ := Q.rowThrough hx
    exact ⟨t,h,mem_iff.mp m⟩
  · intro t ht u hu a b ha hb e
    exact Q.same ht hu (mem_v _ ha) (mem_iff.mpr ⟨b,hb,e.symm⟩)
  · intro t ht a ha k hk e
    let p := side t a
    have hp := sides ht.1 ha
    obtain ⟨lt,vy⟩ := bounds hp
    have vx := Nat.lt_trans lt vy
    have d := (offset hp).2.2 k hk
    rw [e] at d
    have m := (rot hp).1.mp d.symm
    obtain ⟨x,y⟩ := endpoints ht.1 ha
    have col : D.role (Q.pt 26) (Q.pt (small p)) = D.role (Q.pt 26) (Q.pt (large p)) := by
      rw [Q.incident _ vx,Q.incident _ vy,m]
    have c := D.close _ _ _ (Q.different (by decide) (Nat.lt_trans vx (by decide)) (by omega))
      (Q.different (by decide) (Nat.lt_trans vy (by decide)) (by omega))
      (Q.different (Nat.lt_trans vx (by decide)) (Nat.lt_trans vy (by decide)) (Nat.ne_of_lt lt)) col
    have z := (Q.infinity vx).mp (c.symm.trans (ht.2 _ _ x y (Nat.ne_of_lt lt)))
    exact (bne_iff_ne.mp (Bool.and_eq_true_iff.mp ((read ht.1).1 _ x)).2) z
  · intro p hp ne
    obtain ⟨k,hk,e⟩ : ∃ k, k < 13 ∧ Q.colour p = Q.cl k := by
      exact Q.allRoles (Q.colour p)
    let q := shifted (back k) p
    have hv : back k < 13 := Nat.mod_lt _ (by decide)
    have hq := ((rot hp).2 _ hv).1.1
    have eq := ((rot hp).2 k hk).2
    have col := (Q.equiv hq hk).mp (by rw [eq,e])
    obtain ⟨t,ht,a,ha,g⟩ := Q.baseEdge hq (fun d => ne (((offset hp).2.2 _ hv).symm.trans d)) col
    exact ⟨t,ht,a,k,ha,hk,by rw [g,eq]⟩
  · intro t ht u hu a b k l ha hb hk hl eq
    have v {s i : Nat} (h : Q.firstClass s) (hi : i < 3) : Q.colour (side s i) = Q.cl 0 := by
      obtain ⟨x,y⟩ := endpoints h.1 hi
      exact h.2 _ _ x y (Nat.ne_of_lt (bounds (sides h.1 hi)).1)
    have p := sides ht.1 ha
    have q := sides hu.1 hb
    have f := (Q.equiv p hk).mpr (v ht ha)
    have g := (Q.equiv q hl).mpr (v hu hb)
    rw [eq,g] at f
    have lk := Q.diff _ _ hl hk f
    subst l
    have samePair := ((rot p).2 k hk).1.2.symm.trans
      ((congrArg (shifted (back k)) eq).trans ((rot q).2 k hk).1.2)
    have x := (endpoints ht.1 ha).1
    rw [samePair] at x
    have tu := Q.same ht hu x (endpoints hu.1 hb).1
    subst u
    exact ⟨rfl,same_side ht.1 ha hb samePair⟩

end Kirkman27.Chart
