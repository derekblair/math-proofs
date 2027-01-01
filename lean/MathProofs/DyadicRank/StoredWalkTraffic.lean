import MathProofs.DyadicRank.StoredWalkCover

/-! Survey and price the compact-row, bucket, stack and directory loops
separately from the fresh records. These are data accesses and field
allowances. The interpreter for linked storage is a separate interface. -/
namespace DyadicRank.StoredWalk
variable {n : Nat}

def arcs (N : Graph n) := totalOn (List.finRange n) fun x => (row N x).length
def raw (N : Graph n) := totalOn (List.finRange n) fun x => (N x).length

theorem arcs_le (N : Graph n) : arcs N ≤ raw N := by
  apply total_mono
  intro x
  exact (unique_nodup _).length_le_of_subset (fun _ h => (mem_unique _ _).mp h)

theorem walks_degree (N : Graph n) (r : Nat) (h : ∀ z, (row N z).length ≤ r) :
    walks N ≤ r * arcs N := by
  have step (x : Fin n) : (scan N x).length ≤ r * (row N x).length := by
    rw [scan_size]
    induction row N x with
    | nil => simp
    | cons z zs ih =>
      rw [List.length_cons, Nat.mul_succ, Nat.add_comm]
      exact Nat.add_le_add (h z) ih
  unfold walks arcs totalOn
  induction List.finRange n with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, Nat.mul_add]
    exact Nat.add_le_add (step x) ih

theorem walks_le (N : Graph n) : walks N ≤ n * raw N := by
  refine Nat.le_trans (walks_degree N n ?_) (Nat.mul_le_mul_left _ (arcs_le N))
  intro z
  refine Nat.le_trans ?_ (Nat.le_of_eq (List.length_finRange (n := n)))
  exact (unique_nodup _).length_le_of_subset (fun i _ => List.mem_finRange i)

def setup (N : Graph n) := (2*n + 4*raw N) + (5*n + 3*raw N + 2*arcs N + 1) + 3*arcs N

theorem setup_le (N : Graph n) : setup N ≤ 7*n + 12*raw N + 1 := by
  have := arcs_le N
  unfold setup
  omega

def visits (N : Graph n) (b : Nat) :=
  (2*n + 3*arcs N + walks N) +
  ((1+3*b)*useful N + (3+b)*active N + 2) +
  (n + (3+b)*useful N + (3+b)*active N + 2)

theorem visits_le (N : Graph n) {b p : Nat} (h : b ≤ p) :
    visits N b ≤ 3*n + 3*arcs N + 4 + (11+6*p)*walks N := by
  obtain ⟨ha,hu⟩ := survey N
  have hv := Nat.le_trans ha hu
  have h₁ := Nat.mul_le_mul h hu
  have h₂ := Nat.mul_le_mul h hv
  unfold visits
  simp only [Nat.add_mul, Nat.mul_assoc, Nat.one_mul]
  omega

def need (p : Nat) (N : Graph n) (ws : List (List Nat)) :=
  cursor (base p n) (compile p N ws).code + 2 + 6*ws.length

theorem need_le (p : Nat) (N : Graph n) (ws : List (List Nat)) :
    need p N ws ≤ 7 + 2*((p+2)*n) + 6*ws.length*(1+(3*p+2)*walks N) := by
  have := prefix_bound p N ws
  unfold need cursor base
  rw [Nat.mul_add (6*ws.length), Nat.mul_one, Nat.mul_assoc 6]
  omega

def charge (p : Nat) (N : Graph n) (ws : List (List Nat)) :=
  let s := (p+2)*n
  let g := (compile p N ws).code.length + ws.length
  1 + 2*(s+3) + 25*g + 1 + 1 + 2*s +
    totalOn ws (fun w => visits N (decode p w).length)

theorem charge_le (p : Nat) (N : Graph n) (ws : List (List Nat)) :
    charge p N ws ≤ 9 + 4*((p+2)*n) +
      ws.length*(3*n + 3*arcs N + 29 + (61+81*p)*walks N) := by
  have hv : totalOn ws (fun w => visits N (decode p w).length) ≤
      ws.length*(3*n + 3*arcs N + 4 + (11+6*p)*walks N) := by
    induction ws with
    | nil => exact Nat.zero_le _
    | cons w ws ih =>
      rw [List.length_cons, Nat.succ_mul, Nat.add_comm]
      exact Nat.add_le_add (visits_le N (decode_size p w).2) ih
  have hg := prefix_bound p N ws
  unfold charge
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc, Nat.mul_comm ws.length] at hv hg ⊢
  omega

end DyadicRank.StoredWalk
