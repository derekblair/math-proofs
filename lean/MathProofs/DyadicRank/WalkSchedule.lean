import MathProofs.DyadicRank.WalkSelect

/-! Discover a list of jobs from the raw directed host. The meter is a
logical schedule on the traversed rows, walks and touched endpoints. -/
namespace DyadicRank.Sieve.Pinned.Discovery
open Finset
open Route (Input Panel height)
variable {n : ℕ}

def walkRate (n : ℕ) := 4*(height n+1)+8
def testRate (n p : ℕ) := 2*(height n+1)+p+6

def stage (b : Panel n) (p : ℕ) (x : Fin n) : Buckets n × ℕ :=
  if p = 0 then
    (⟨.nil,List.finRange n⟩,2+n*(height n+5))
  else
    let xs := keys b x
    let es := expand (keys b) xs
    let u := group x es
    (u,height n+6 + xs.length*(height n+4) + es.length*walkRate n +
      u.touched.length*testRate n p)

theorem stage_eq (b : Panel n) (p : ℕ) (x : Fin n) :
    (stage b p x).1 = candidates b p x := by
  by_cases h : p = 0 <;> simp [stage,candidates,h,events]

def scan (b : Panel n) (p : ℕ) : List (Fin n) → List (Job n) × ℕ
  | [] => ([],1)
  | x::xs =>
    let u := stage b p x
    let v := scan b p xs
    (offer p x (payload p u.1) u.1.touched ++ v.1,u.2+v.2)

def discover (N : Input n) (p : ℕ) :=
  let b := host N p
  let v := scan b.1 p (List.finRange n)
  (v.1,b.2+v.2)

theorem scan_keys (b : Panel n) (p : ℕ) (xs : List (Fin n)) :
    (scan b p xs).1.map Prod.fst = expand (ends b p) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [scan,expand,List.flatMap_cons]
    simp only [List.map_append,ih,stage_eq,offer_keys,ends,expand]

theorem scan_payload (b : Panel n) (p : ℕ) (xs : List (Fin n))
    (j : Job n) (hj : j ∈ (scan b p xs).1) :
    j.2 = payload p (candidates b p j.1.1) j.1.2 := by
  induction xs with
  | nil => simp [scan] at hj
  | cons x xs ih =>
    simp only [scan,stage_eq,List.mem_append] at hj
    rcases hj with h | h
    · obtain ⟨he,hl⟩ := offer_images _ _ _ _ _ h
      rw [he]
      exact hl
    · exact ih h

structure Covers (N : Input n) (p : ℕ) (js : List (Job n)) : Prop where
  unique : (js.map Prod.fst).Nodup
  support : (js.map Prod.fst).toFinset = eligible N p
  data : ∀ j ∈ js, j.2.Nodup ∧
    (if p = 0 then j.2 = [] else j.2.toFinset = allowed N j.1.1 j.1.2)

theorem discover_spec (N : Input n) (p : ℕ) : Covers N p (discover N p).1 := by
  let b := (host N p).1
  change Covers N p (scan b p (List.finRange n)).1
  constructor
  · rw [scan_keys]
    exact expand_nodup _ _ (List.nodup_finRange _) (ends_nodup b p)
  · rw [scan_keys]
    ext ⟨x,y⟩
    rw [List.mem_toFinset,mem_expand]
    exact (and_iff_right (List.mem_finRange x)).trans (mem_ends N p x y)
  · intro j hj
    rw [scan_payload b p _ j hj]
    exact payload_spec N p j.1.1 j.1.2

theorem Covers.sum {N : Input n} {p : ℕ} {js : List (Job n)} (h : Covers N p js)
    {A : Type} [AddCommMonoid A] (g : Job n → A) (f : Key n → A)
    (he : ∀ j ∈ js, g j = f j.1) :
    (js.map g).sum = ∑ t ∈ eligible N p, f t := by
  rw [← h.support,List.sum_toFinset f h.unique,List.map_map]
  exact congrArg List.sum (List.map_congr_left he)

theorem Covers.count {N : Input n} {p : ℕ} {js : List (Job n)} (h : Covers N p js) :
    js.length = (eligible N p).card := by
  rw [← h.support,List.toFinset_card_of_nodup h.unique,List.length_map]

theorem Covers.image_count {N : Input n} {p : ℕ} {js : List (Job n)} (h : Covers N p js)
    (hp : 0 < p) :
    (js.map fun j => j.2.length).sum = ∑ t ∈ eligible N p, (allowed N t.1 t.2).card := by
  apply h.sum
  intro j hj
  obtain ⟨hd,he⟩ := h.data j hj
  rw [ite_eq_right hp.ne'] at he
  rw [← List.toFinset_card_of_nodup hd,he]

end DyadicRank.Sieve.Pinned.Discovery
