import MathProofs.DyadicRank.WalkBuckets

/-! Each retained job carries the actual list of middle images.
The threshold test inspects at most p cells even on a long bucket. -/
namespace DyadicRank.Sieve.Pinned.Discovery
open Route (Input Panel)
variable {n : ℕ}

abbrev Job (n : ℕ) := Key n × List (Fin n)

def enough : ℕ → List (Fin n) → Bool
  | 0, _ => true
  | _+1, [] => false
  | p+1, _::l => enough p l

theorem enough_iff (p : ℕ) (l : List (Fin n)) : enough p l = true ↔ p ≤ l.length := by
  induction p generalizing l with
  | zero => simp [enough]
  | succ p ih => cases l <;> simp [enough,ih]

def offer (p : ℕ) (x : Fin n) (f : Fin n → List (Fin n)) :
    List (Fin n) → List (Job n)
  | [] => []
  | y::ys =>
    let l := f y
    let rest := offer p x f ys
    if x ≠ y ∧ enough p l = true then ((x,y),l)::rest else rest

def targets (p : ℕ) (x : Fin n) (f : Fin n → List (Fin n)) (ys : List (Fin n)) :=
  ys.filter fun y => decide (x ≠ y ∧ enough p (f y) = true)

theorem offer_keys (p : ℕ) (x : Fin n) (f : Fin n → List (Fin n)) (ys : List (Fin n)) :
    (offer p x f ys).map Prod.fst = (targets p x f ys).map fun y => (x,y) := by
  unfold targets
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    by_cases h : x ≠ y ∧ enough p (f y) = true <;> simp [offer,List.filter_cons,h,ih]

theorem offer_images (p : ℕ) (x : Fin n) (f : Fin n → List (Fin n)) (ys : List (Fin n))
    (j : Job n) (hj : j ∈ offer p x f ys) : j.1.1 = x ∧ j.2 = f j.1.2 := by
  induction ys with
  | nil => simp [offer] at hj
  | cons y ys ih =>
    simp only [offer] at hj
    split at hj
    · rcases List.mem_cons.mp hj with rfl | ht
      · exact ⟨rfl,rfl⟩
      · exact ih ht
    · exact ih hj

/-- At zero arity the host is irrelevant. The empty lists are sufficient
for the empty product, including for pairs with no connecting walk. -/
def candidates (b : Panel n) (p : ℕ) (x : Fin n) : Buckets n :=
  if p = 0 then ⟨.nil,List.finRange n⟩ else group x (events b x)

def payload (p : ℕ) (u : Buckets n) (y : Fin n) :=
  if p = 0 then [] else images u y

def ends (b : Panel n) (p : ℕ) (x : Fin n) :=
  let u := candidates b p x
  targets p x (payload p u) u.touched

def host (N : Input n) (p : ℕ) : Panel n × ℕ :=
  if p = 0 then (.nil,0) else prepare N

theorem ends_nodup (b : Panel n) (p : ℕ) (x : Fin n) : (ends b p x).Nodup := by
  have hd : (candidates b p x).touched.Nodup := by
    unfold candidates
    split
    · exact List.nodup_finRange n
    · exact (group_indexed x _).1.1
  exact hd.filter _

theorem mem_ends (N : Input n) (p : ℕ) (x y : Fin n) :
    y ∈ ends (host N p).1 p x ↔ (x,y) ∈ eligible N p := by
  by_cases hp : p = 0
  · subst p
    simp [ends,candidates,targets,enough,eligible]
  let u := group x (events (prepare N).1 x)
  have hi : y ∈ u.touched ↔ images u y ≠ [] := (group_indexed x _).1.2 y
  obtain ⟨hd,he⟩ := bucket_spec N x y
  have hl : (images u y).length = (allowed N x y).card :=
    (List.toFinset_card_of_nodup hd).symm.trans (congrArg Finset.card he)
  have hc : candidates (host N p).1 p x = u := by
    simp only [host,candidates,ite_eq_right hp,u]
  have hpay : payload p u = images u := by
    funext z
    simp only [payload,ite_eq_right hp]
  have hm : y ∈ ends (host N p).1 p x ↔
      y ∈ u.touched ∧ (x ≠ y ∧ p ≤ (images u y).length) := by
    simp only [ends,hc,hpay,targets,List.mem_filter,decide_eq_true_eq,enough_iff]
  rw [hm,hi,hl]
  simp only [eligible,Finset.mem_filter,Finset.mem_univ,true_and]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  intro hempty
  rw [hempty,List.length_nil] at hl
  exact hp (Nat.eq_zero_of_le_zero (h.2.trans hl.ge))

theorem payload_spec (N : Input n) (p : ℕ) (x y : Fin n) :
    let l := payload p (candidates (host N p).1 p x) y
    l.Nodup ∧ (if p = 0 then l = [] else l.toFinset = allowed N x y) := by
  by_cases hp : p = 0
  · simp [payload,hp]
  · simpa only [payload,candidates,host,ite_eq_right hp] using bucket_spec N x y

end DyadicRank.Sieve.Pinned.Discovery
