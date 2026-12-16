prelude
import Init.Data.List.Pairwise
import Init.Omega
import Init.Data.Int.Pow
import Init.RCases
import Init.ByCases

namespace EGThetaInit

universe u
variable {V : Type u}

def arm (u v : V) (p : List V) : List V := u :: (p ++ [v])
def cycleVertices (u : V) (p : List V) (v : V) (q : List V) : List V :=
  u :: (p ++ v :: q)

/-- A route whose explicit listed vertices are the interior, excluding endpoints. -/
def Route (E : V → V → Prop) (u : V) (p : List V) (v : V) : Prop :=
  match p with
  | [] => E u v
  | z :: zs => E u z ∧ Route E z zs v

theorem route_join {E : V → V → Prop} {u v w : V} {p q : List V}
    (hp : Route E u p v) (hq : Route E v q w) :
    Route E u (p ++ v :: q) w := by
  induction p generalizing u with
  | nil => exact ⟨hp, hq⟩
  | cons z p ih => exact ⟨hp.1, ih hp.2⟩

theorem route_reverse {E : V → V → Prop} (hs : ∀ {u v}, E u v → E v u)
    {u v : V} {p : List V} (hp : Route E u p v) :
    Route E v p.reverse u := by
  induction p generalizing u with
  | nil => exact hs hp
  | cons z p ih =>
    rw [List.reverse_cons]
    exact route_join (ih hp.2) (show Route E z [] u from hs hp.1)

/-- The proper prefix sequence is injective; the route returns to its start. -/
def SimpleCycle (E : V → V → Prop) (u : V) (p : List V) : Prop :=
  (u :: p).Nodup ∧ Route E u p u ∧ 3 ≤ p.length + 1

theorem nodup_cycleVertices {u v : V} {p q : List V}
    (hp : (arm u v p).Nodup) (hq : (arm v u q).Nodup)
    (hd : ∀ x, x ∈ p → x ∉ q) :
    (cycleVertices u p v q).Nodup := by
  have hp0 : ((u :: p) ++ [v]).Nodup := hp
  have hq0 : ((v :: q) ++ [u]).Nodup := hq
  rw [List.nodup_append] at hp0 hq0
  change ((u :: p) ++ (v :: q)).Nodup
  rw [List.nodup_append]
  refine ⟨hp0.1, hq0.1, ?_⟩
  intro x hx y hy exy
  subst y
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hq0.2.2 x hy x (by simp) rfl
  · rcases List.mem_cons.mp hy with rfl | hy
    · exact hp0.2.2 x (List.mem_cons_of_mem _ hx) x (by simp) rfl
    · exact hd x hx hy

theorem equal_dyadic_arms {E : V → V → Prop} {u v : V} {p q : List V}
    {k : Nat} (hk : 0 < k)
    (hp : (arm u v p).Nodup) (hq : (arm v u q).Nodup)
    (hd : ∀ x, x ∈ p → x ∉ q)
    (ep : Route E u p v) (eq : Route E v q u)
    (lp : p.length + 1 = 2 ^ k) (lq : q.length + 1 = 2 ^ k) :
    SimpleCycle E u (p ++ v :: q) ∧
      (cycleVertices u p v q).length = 2 ^ (k+1) := by
  have hlen : (cycleVertices u p v q).length = 2 ^ (k+1) := by
    simp only [cycleVertices, List.length_cons, List.length_append, Nat.pow_succ]
    omega
  have hpow : 2 ≤ 2 ^ k := by
    cases k with
    | zero => omega
    | succ i =>
      have hpos : 0 < 2 ^ i := Nat.pow_pos (by decide)
      rw [Nat.pow_succ]
      omega
  refine ⟨⟨nodup_cycleVertices hp hq hd, route_join ep eq, ?_⟩, hlen⟩
  simp only [List.length_append, List.length_cons]
  omega

theorem reverse_arm (u v : V) (p : List V) :
    (arm u v p).reverse = arm v u p.reverse := by
  simp [arm, List.reverse_cons, List.reverse_append]

theorem nodup_reverse {xs : List V} (h : xs.Nodup) : xs.reverse.Nodup := by
  apply (List.pairwise_reverse).mpr
  exact h.imp (fun hne he => hne he.symm)

theorem theta_substitute {E : V → V → Prop} (hs : ∀ {u v}, E u v → E v u)
    {u v : V} {p p' q : List V} {k : Nat} (hk : 0 < k)
    (hp : (arm u v p).Nodup) (hp' : (arm u v p').Nodup) (hq : (arm u v q).Nodup)
    (ep : Route E u p v) (ep' : Route E u p' v) (eq : Route E u q v)
    (d : ∀ x, x ∈ p → x ∉ q) (d' : ∀ x, x ∈ p' → x ∉ q)
    (lp : p.length + 1 = 2 ^ k) (lp' : p'.length = p.length)
    (lq : q.length + 1 = 2 ^ k) :
    SimpleCycle E u (p ++ v :: q.reverse) ∧
    SimpleCycle E u (p' ++ v :: q.reverse) ∧
    (cycleVertices u p' v q.reverse).length = (cycleVertices u p v q.reverse).length ∧
    (cycleVertices u p' v q.reverse).length = 2 ^ (k + 1) := by
  have hqr : (arm v u q.reverse).Nodup := by
    rw [← reverse_arm]
    exact nodup_reverse hq
  have eqr : Route E v q.reverse u := route_reverse hs eq
  have lqr : q.reverse.length + 1 = 2 ^ k := by simpa using lq
  have hd : ∀ x, x ∈ p → x ∉ q.reverse := by
    intro x hx hxq
    exact d x hx (List.mem_reverse.mp hxq)
  have hd' : ∀ x, x ∈ p' → x ∉ q.reverse := by
    intro x hx hxq
    exact d' x hx (List.mem_reverse.mp hxq)
  obtain ⟨hc, ln⟩ := equal_dyadic_arms hk hp hqr hd ep eqr lp lqr
  obtain ⟨hc', ln'⟩ := equal_dyadic_arms hk hp' hqr hd' ep' eqr (by rw [lp']; exact lp) lqr
  exact ⟨hc, hc', ln'.trans ln.symm, ln'⟩

#print axioms equal_dyadic_arms
#print axioms theta_substitute

end EGThetaInit
