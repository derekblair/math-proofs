import MathProofs.DyadicRank.Bucket

/-! A directed rectangle is indexed by source ID. Construct the target
mask once and store each filtered row together with its key dictionary. -/
namespace DyadicRank.Route
open Finset
variable {n : ℕ}

abbrev Input (n : ℕ) := Fin n → List (Fin n)
abbrev Panel (n : ℕ) := Trie (Row n)

def row (b : Panel n) (x : Fin n) := (fetch b x).1.getD (empty n)

def fill (N : Input n) (t : Row n) : List (Fin n) → Panel n × ℕ
  | [] => (.nil, 0)
  | x :: xs =>
    let a := fill N t xs
    let p := pack (member t) (N x)
    let b := write a.1 x p
    (b.1, a.2 + p.cost + b.2 + 1)

def panel (N : Input n) (xs ys : List (Fin n)) :=
  let t := mask ys
  let a := fill N t xs
  (a.1, t.cost + a.2)

theorem row_fill (N : Input n) (t : Row n) (xs : List (Fin n)) (x : Fin n) (hx : x ∈ xs) :
    row (fill N t xs).1 x = pack (member t) (N x) := by
  induction xs with
  | nil => simp at hx
  | cons z xs ih =>
    by_cases e : x = z
    · simp [fill, row, e]
    · simpa [fill, row, e] using ih ((List.mem_cons.mp hx).resolve_left e)

theorem panel_spec (N : Input n) (xs ys : List (Fin n)) (x : Fin n) (hx : x ∈ xs) :
    let r := row (panel N xs ys).1 x
    Good r ∧ r.keys.toFinset = (N x).toFinset ∩ ys.toFinset := by
  simp only [panel, row_fill N _ _ _ hx]
  refine ⟨(pack_spec _ _).1, ?_⟩
  ext y
  simp only [List.mem_toFinset, mem_inter, (pack_spec _ _).2, mask_mem]

def volume (N : Input n) (xs : List (Fin n)) := ∑ x ∈ xs.toFinset, (N x).length

theorem fill_cost (N : Input n) (t : Row n) (xs : List (Fin n)) (hd : xs.Nodup) :
    (fill N t xs).2 ≤ volume N xs * step n + xs.length * (height n+2) := by
  induction xs with
  | nil => simp [fill]
  | cons x xs ih =>
    obtain ⟨hx,hs⟩ := List.nodup_cons.mp hd
    have hv : volume N (x :: xs) = (N x).length + volume N xs := by
      rw [volume, List.toFinset_cons, sum_insert (by simpa using hx)]
      rfl
    have hp := pack_cost (member t) (N x)
    have hi := ih hs
    simp only [fill, write_cost, hv, List.length_cons, Nat.succ_mul, Nat.add_mul]
    omega

theorem panel_cost (N : Input n) (xs ys : List (Fin n)) (hd : xs.Nodup) :
    (panel N xs ys).2 ≤ (ys.length + volume N xs) * step n + xs.length * (height n+2) := by
  have hm := pack_cost (fun _ => true) ys
  rw [add_mul, add_assoc]
  exact Nat.add_le_add hm (fill_cost _ _ _ hd)

/-- Query the two row dictionaries, then probe the second membership
trie on every key in the first. -/
def dot (b : Panel n) (x y : Fin n) :=
  let a := hits (row b y) (row b x).keys
  ((a.1 : ℤ), (fetch b x).2 + (fetch b y).2 + a.2)

theorem dot_spec (N : Input n) (xs ys : List (Fin n)) (i j : xs.toFinset) :
    let R := Sparse.support N xs.toFinset ys.toFinset
    let a := dot (panel N xs ys).1 i.val j.val
    a.1 = Sparse.overlap R i j ∧ a.2 = (2+(R i).card) * (height n+1) := by
  obtain ⟨hi,ei⟩ := panel_spec N xs ys i.val (List.mem_toFinset.mp i.property)
  obtain ⟨hj,ej⟩ := panel_spec N xs ys j.val (List.mem_toFinset.mp j.property)
  obtain ⟨ha,hb⟩ := hits_spec _ hj _ hi.1
  rw [ei, ej] at ha
  rw [← List.toFinset_card_of_nodup hi.1, ei] at hb
  simp only [dot, fetch_cost, ha, hb, Sparse.overlap]
  constructor
  · rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, filter_mem_eq_inter]
    rfl
  · unfold Sparse.support
    ring

def queryCost (xs : List (Fin n)) (b : Panel n) (s t : Finset xs.toFinset) :=
  ∑ i ∈ s, ∑ j ∈ t, (dot b i.val j.val).2

theorem query_eq (N : Input n) (xs ys : List (Fin n)) (s t : Finset xs.toFinset) :
    queryCost xs (panel N xs ys).1 s t =
      t.card * (2*s.card + Sparse.mass (Sparse.support N xs.toFinset ys.toFinset) s) *
        (height n + 1) := by
  unfold queryCost Sparse.mass
  simp_rw [fun i j => (dot_spec N xs ys i j).2, sum_const, smul_eq_mul]
  rw [← Finset.mul_sum, ← Finset.sum_mul, sum_add_distrib, sum_const, smul_eq_mul]
  ring

end DyadicRank.Route
