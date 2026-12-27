import MathProofs.DyadicRank.PairBounds
import MathProofs.DyadicRank.RouteBlock

/-! Enumerate directed two-step walks by source from a single panel
of distinct outgoing neighbors. Each row uses the actual list order. -/
namespace DyadicRank.Sieve.Pinned.Discovery
open Finset
open Route (Input Panel row)
variable {n : ℕ}

abbrev Key (n : ℕ) := Fin n × Fin n

def expand (f : Fin n → List (Fin n)) (xs : List (Fin n)) :=
  xs.flatMap fun x => (f x).map fun y => (x,y)

theorem mem_expand (f : Fin n → List (Fin n)) (xs : List (Fin n)) (x y : Fin n) :
    (x,y) ∈ expand f xs ↔ x ∈ xs ∧ y ∈ f x := by
  constructor
  · intro h
    obtain ⟨a,ha,hs⟩ := List.mem_flatMap.mp h
    obtain ⟨b,hb,he⟩ := List.mem_map.mp hs
    cases he
    exact ⟨ha,hb⟩
  · rintro ⟨hx,hy⟩
    exact List.mem_flatMap.mpr ⟨x,hx,List.mem_map.mpr ⟨y,hy,rfl⟩⟩

theorem expand_nodup (f : Fin n → List (Fin n)) (xs : List (Fin n))
    (hx : xs.Nodup) (hf : ∀ x, (f x).Nodup) : (expand f xs).Nodup := by
  induction xs with
  | nil => simp [expand]
  | cons x xs ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp hx
    rw [expand,List.flatMap_cons]
    refine List.nodup_append.mpr ⟨List.Nodup.map (fun _ _ e => congrArg Prod.snd e) (hf x),
      ih ht,?_⟩
    intro t h s hs he
    subst s
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp h
    exact hn ((mem_expand f xs x y).mp hs).1

theorem expand_length (f : Fin n → List (Fin n)) (xs : List (Fin n)) (hx : xs.Nodup) :
    (expand f xs).length = ∑ x ∈ xs.toFinset, (f x).length := by
  rw [List.sum_toFinset _ hx]
  clear hx
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [expand,List.flatMap_cons,List.length_append,List.length_map,List.map_cons,List.sum_cons]
    exact congrArg ((f x).length + ·) ih

def prepare (N : Input n) := Route.panel N (List.finRange n) (List.finRange n)
def keys (b : Panel n) (x : Fin n) := (row b x).keys
def events (b : Panel n) (x : Fin n) := expand (keys b) (keys b x)

theorem ids (n : ℕ) : (List.finRange n).toFinset = univ := by
  ext x
  simp

theorem keys_spec (N : Input n) (x : Fin n) :
    (keys (prepare N).1 x).Nodup ∧ (keys (prepare N).1 x).toFinset = (N x).toFinset := by
  obtain ⟨hg,he⟩ := Route.panel_spec N (List.finRange n) (List.finRange n) x
    (List.mem_finRange x)
  rw [ids,inter_univ] at he
  exact ⟨hg.1,he⟩

theorem mem_keys (N : Input n) (x a : Fin n) :
    a ∈ keys (prepare N).1 x ↔ a ∈ N x := by
  rw [← List.mem_toFinset,(keys_spec N x).2,List.mem_toFinset]

theorem events_spec (N : Input n) (x : Fin n) :
    (events (prepare N).1 x).Nodup ∧
      ∀ a y, (a,y) ∈ events (prepare N).1 x ↔ a ∈ N x ∧ y ∈ N a := by
  refine ⟨expand_nodup _ _ (keys_spec N x).1 (fun a => (keys_spec N a).1),?_⟩
  intro a y
  rw [events,mem_expand,mem_keys,mem_keys]

def rawCount (N : Input n) := ∑ x, (N x).length

theorem prepare_cost (N : Input n) :
    (prepare N).2 ≤ (n+rawCount N)*Route.step n + n*(Route.height n+2) := by
  have h := Route.panel_cost N (List.finRange n) (List.finRange n) (List.nodup_finRange n)
  rw [Route.volume,ids,List.length_finRange] at h
  exact h

theorem keys_length (N : Input n) (x : Fin n) :
    (keys (prepare N).1 x).length = (N x).toFinset.card := by
  rw [← List.toFinset_card_of_nodup (keys_spec N x).1,(keys_spec N x).2]

theorem keys_bound (N : Input n) :
    (∑ x, (keys (prepare N).1 x).length) ≤ rawCount N := by
  refine sum_le_sum fun x _ => ?_
  rw [keys_length]
  exact (N x).toFinset_card_le

/-- Changing the order of summation gives the exact volume, including
walks with repeated vertices which the bucket pass will test. -/
theorem events_total (N : Input n) :
    (∑ x, (events (prepare N).1 x).length) = walks N := by
  have he (x : Fin n) : (events (prepare N).1 x).length =
      ∑ a : Fin n, if a ∈ N x then (N a).toFinset.card else 0 := by
    rw [events,expand_length _ _ (keys_spec N x).1,(keys_spec N x).2,← sum_filter]
    have h : (univ.filter fun a => a ∈ N x) = (N x).toFinset := by ext; simp
    rw [h]
    exact sum_congr rfl fun a _ => keys_length N a
  simp_rw [he]
  rw [sum_comm,walks]
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_filter,sum_const,Nat.nsmul_eq_mul,sources]

end DyadicRank.Sieve.Pinned.Discovery
