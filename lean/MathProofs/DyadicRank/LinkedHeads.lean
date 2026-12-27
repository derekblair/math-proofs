import MathProofs.DyadicRank.WalkBuckets

/-! A length disambiguates an empty chain from a link to cell zero.
Only a first visit appends the endpoint. The append order is the
reverse of the order in which the writer must consume the endpoints. -/
namespace DyadicRank.Sieve.Pinned.Discovery.Linked
variable {n : ℕ}

abbrev Heads := Array (ℕ × ℕ)
abbrev Nodes (n : ℕ) := Array (Fin n × ℕ)

def lookup (h : Heads) (y : Fin n) := h[y.val]?.getD (0,0)

def Blank (n : ℕ) (h : Heads) : Prop :=
  h.size = n ∧ ∀ y : Fin n, lookup h y = (0,0)

theorem blank_start (n : ℕ) : Blank n (Array.replicate n (0,0)) := by
  refine ⟨by simp,fun y => ?_⟩
  simp [lookup,Array.getElem?_replicate,y.isLt]

theorem lookup_set {h : Heads} (hs : h.size = n) (y z : Fin n) (v : ℕ × ℕ) :
    lookup (h.setIfInBounds y.val v) z = if z = y then v else lookup h z := by
  have hy : y.val < h.size := by rw [hs]; exact y.isLt
  by_cases e : z = y
  · subst z
    simp [lookup,Array.getElem?_setIfInBounds,hy]
  · have ne : z.val ≠ y.val := fun t => e (Fin.ext t)
    simp [lookup,Array.getElem?_setIfInBounds,hy,e,ne,Ne.symm ne]

def Chain (a : Nodes n) : ℕ → List (Fin n) → Prop
  | i, [] => i = 0
  | i, x::xs => i < a.size ∧ ∃ j, a[i]? = some (x,j) ∧ Chain a j xs

theorem Chain.bound {a : Nodes n} {i : ℕ} {xs : List (Fin n)}
    (hc : Chain a i xs) : i ≤ a.size := by
  cases xs with
  | nil => exact (show i = 0 from hc).trans_le (Nat.zero_le _)
  | cons x xs =>
    rw [Chain] at hc
    exact hc.1.le

theorem Chain.push {a : Nodes n} {i : ℕ} {xs : List (Fin n)}
    (hc : Chain a i xs) (v : Fin n × ℕ) : Chain (a.push v) i xs := by
  induction xs generalizing i with
  | nil => exact hc
  | cons x xs ih =>
    rw [Chain] at hc ⊢
    obtain ⟨hi,j,he,ht⟩ := hc
    refine ⟨by rw [Array.size_push]; omega,j,?_,ih ht⟩
    simpa [Array.getElem?_push,hi,hi.ne] using he

structure Bin (n : ℕ) where
  heads : Heads
  nodes : Nodes n
  live : Array (Fin n)
  visits : ℕ

structure Represents (r : Bin n) (u : Buckets n) : Prop where
  width : r.heads.size = n
  order : r.live.toList = u.touched.reverse
  count : ∀ y, (lookup r.heads y).1 = (images u y).length
  links : ∀ y, Chain r.nodes (lookup r.heads y).2 (images u y)
  back : ∀ i v, r.nodes[i]? = some v → v.2 ≤ i

def insertNode (a y : Fin n) (r : Bin n) : Bin n :=
  let h := lookup r.heads y
  ⟨r.heads.setIfInBounds y.val (h.1+1,r.nodes.size),
    r.nodes.push (a,h.2),if h.1 = 0 then r.live.push y else r.live,r.visits⟩

theorem Represents.insert {r : Bin n} {u : Buckets n} (hr : Represents r u)
    (a y : Fin n) : Represents (insertNode a y r) (record a y u) := by
  constructor
  · simp only [insertNode,Array.size_setIfInBounds,hr.width]
  · change (if (lookup r.heads y).1 = 0 then r.live.push y else r.live).toList =
      (if images u y = [] then y::u.touched else u.touched).reverse
    by_cases he : images u y = [] <;> simp [hr.count,he,hr.order]
  · intro z
    simp only [insertNode,lookup_set hr.width,read_record]
    by_cases he : z = y
    · subst z
      simp [hr.count]
    · simp [he,hr.count]
  · intro z
    simp only [insertNode,lookup_set hr.width,read_record]
    by_cases he : z = y
    · subst z
      rw [if_pos rfl,if_pos rfl,Chain]
      exact ⟨by simp,(lookup r.heads y).2,by simp [Array.getElem?_push],(hr.links y).push _⟩
    · rw [if_neg he,if_neg he]
      exact (hr.links z).push _
  · intro i v hv
    change (r.nodes.push (a,(lookup r.heads y).2))[i]? = some v at hv
    by_cases hi : i = r.nodes.size
    · subst i
      have he : (a,(lookup r.heads y).2) = v := by simpa [Array.getElem?_push] using hv
      rw [← he]
      exact (hr.links y).bound
    · exact hr.back i v (by simpa [Array.getElem?_push,hi] using hv)

end DyadicRank.Sieve.Pinned.Discovery.Linked
