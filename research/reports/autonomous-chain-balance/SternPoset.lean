import Lean
namespace SternPoset

def datum (p : List Nat) (a b x y : Nat) : Nat → Nat → List Nat → List (Nat × Bool)
  | 0, _, revOrder =>
    let w := revOrder.reverse
    [(2 * (w.head! == a).toNat + (revOrder.head! == b).toNat,
      w.idxOf x < w.idxOf y)]
  | k+1, mask, revOrder =>
    ((List.range p.length).filter (fun i =>
      !mask.testBit i && (mask &&& p[i]!) == p[i]!)).flatMap
      fun i => datum p a b x y k (mask ||| (1 <<< i)) (i::revOrder)

def allFlags (p : List Nat) (a b x y : Nat) : List Nat × List Nat :=
  let d := datum p a b x y p.length 0 []
  ((List.range 4).map fun j => d.countP (fun t => t.1 == j),
   (List.range 4).map fun j => d.countP (fun t => t.1 == j && t.2))

def small := [0,0,3,1]
def center := [0,0,0,7,15,0,31,15]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem exact_flags :
    (allFlags small 0 2 0 1).1 = [1,1,1,2] ∧
    (allFlags small 1 3 0 1).1 = [2,1,1,1] ∧
    (allFlags small 0 3 0 1).1 = [1,1,2,1] ∧
    allFlags center 0 7 4 5 = ([72,30,30,12],[24,8,12,4]) := by decide

def cross (u v : Int × Int) := u.1*v.2 - v.1*u.2

def T (u : Int × Int) := (2*u.1+3*u.2,3*u.1+5*u.2)

def ray : Nat → Int × Int
  | 0 => (2,3)
  | n+1 => T (ray n)

theorem preserve (u v : Int × Int) : cross (T u) (T v) = cross u v := by
  rcases u with ⟨a,b⟩
  rcases v with ⟨c,d⟩
  simp only [T,cross]
  grind

theorem ray_pos (i : Nat) : 0 < (ray i).1 ∧ 0 < (ray i).2 := by
  induction i with
  | zero => decide
  | succ i ih =>
    simp only [ray,T]
    omega

theorem adjacent_cross (i : Nat) : cross (ray i) (ray (i+1)) = 3 := by
  induction i with
  | zero => decide
  | succ i ih =>
    change cross (T (ray i)) (T (ray (i+1))) = 3
    rw [preserve,ih]

theorem cross_trans (u v w : Int × Int) (u2 : 0 < u.2) (v2 : 0 < v.2)
    (w2 : 0 < w.2) (a : 0 < cross u v) (b : 0 < cross v w) :
    0 < cross u w := by
  have h : cross u v * w.2 + cross v w * u.2 = cross u w * v.2 := by
    rcases u with ⟨a,b⟩
    rcases v with ⟨c,d⟩
    rcases w with ⟨e,f⟩
    simp [cross]
    grind
  have hp : 0 < cross u w * v.2 := h ▸ Int.add_pos (Int.mul_pos a w2) (Int.mul_pos b u2)
  exact Int.pos_of_mul_pos_left hp (by omega)

theorem cross_order {i j : Nat} (h : i < j) : 0 < cross (ray i) (ray j) := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases hi : i = j
    · rw [hi, adjacent_cross]; omega
    · have hij : i < j := by omega
      have h1 := ih hij
      have h2 : 0 < cross (ray j) (ray (j+1)) := by rw [adjacent_cross]; omega
      exact cross_trans _ _ _ (ray_pos i).2 (ray_pos j).2 (ray_pos (j+1)).2 h1 h2

theorem exact_critical_sign (m n : Nat) :
    0 ≤ -6 * cross (ray m) (ray n) ↔ n ≤ m := by
  by_cases he : m = n
  · subst n; simp [cross]
  have hs : cross (ray m) (ray n) = -cross (ray n) (ray m) := by simp [cross]; omega
  by_cases hm : m < n
  · have h := cross_order hm; omega
  · have hn : n < m := by omega
    have h := cross_order hn
    omega

def iter {S : Type} (f : S → S) : Nat → S → S
  | 0, x => x
  | n+1, x => f (iter f n x)

theorem no_state_collision {S : Type} (i : S) (A Q : S → S) (endTest : S → Bool)
    (correct : ∀ m n, endTest (iter A n (Q (iter A m i))) = decide (n ≤ m))
    {m n : Nat} (h : m < n) :
    iter A m i ≠ iter A n i := by
  intro e
  have ce := congrArg (fun x => endTest (iter A n (Q x))) e
  rw [correct,correct] at ce
  have hn : ¬ n ≤ m := by omega
  simp [hn] at ce

theorem row_crossing_bound (b c p q : Nat) (hp : 0<p) (hq : 0<q) :
    let d := c*q+p*b+p*q
    b≤d ∧ c≤d ∧ p≤d ∧ q≤d := by
  dsimp
  have hb := Nat.mul_le_mul_right b hp
  have hc := Nat.mul_le_mul_left c hq
  have hx := Nat.mul_le_mul_left p hq
  have hy := Nat.mul_le_mul_right q hp
  simp at hb hc hx hy
  omega

#print axioms exact_flags
#print axioms exact_critical_sign
#print axioms no_state_collision
#print axioms row_crossing_bound


def centralE (u v : Int × Int) : Int :=
  24*u.1*v.1 + 8*u.1*v.2 + 12*u.2*v.1 + 4*u.2*v.2
def centralZ (u v : Int × Int) : Int :=
  72*u.1*v.1 + 30*u.1*v.2 + 30*u.2*v.1 + 12*u.2*v.2

theorem central_algebra (u v : Int × Int) :
  3*centralE u v - centralZ u v = -6*cross u v := by
  rcases u with ⟨a,b⟩; rcases v with ⟨c,d⟩
  simp [centralE,centralZ,cross]
  grind

theorem central_certificate (m n : Nat) :
    (centralZ (ray m) (ray n) ≤ 3*centralE (ray m) (ray n) ∧
      3*centralE (ray m) (ray n) ≤ 2*centralZ (ray m) (ray n)) ↔ n≤m := by
  have h (u v : Int × Int) (ha : 0≤u.1) (hb : 0≤u.2) (hc : 0≤v.1) (hd : 0≤v.2) :
      3*centralE u v ≤ 2*centralZ u v := by
    have p1 := Int.mul_nonneg ha hc
    have p2 := Int.mul_nonneg ha hd
    have p3 := Int.mul_nonneg hb hc
    have p4 := Int.mul_nonneg hb hd
    rcases u with ⟨a,b⟩; rcases v with ⟨c,d⟩
    simp [centralE,centralZ] at *
    grind
  have hu := ray_pos m
  have hv := ray_pos n
  have hhi := h (ray m) (ray n) (by omega) (by omega) (by omega) (by omega)
  have he (u v : Int × Int) : (centralZ u v ≤ 3*centralE u v) ↔
      0 ≤ -6*cross u v := by
    rw [← central_algebra]
    omega
  rw [and_iff_left hhi, he, exact_critical_sign]

#print axioms central_certificate

end SternPoset
