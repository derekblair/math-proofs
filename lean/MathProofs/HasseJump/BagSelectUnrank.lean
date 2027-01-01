import MathProofs.HasseJump.BagSelectTriples
import MathProofs.HasseJump.PrefixRank

/-! # Random access to selected separators and their two full sides

Read the two incidence bits of each name, with the false branch first.
Conditioning the count on these decisions avoids storing a tree of
predecessors. A separate projection enumerates the cuts only on demand.
-/

namespace HasseJump.Frontier.Detour.Select.Index
open Finset
open PrefixRank (Decisions)

variable {n k b : ℕ} {G : Fin n → Fin n → Bool} {U : Area n} {L : Finset (Area n)}

abbrev Key (n : ℕ) := Fin n × Bool

def bit (e : Key n) (z : Triple n) : Bool :=
  decide (e.1 ∈ if e.2 then (encode z).2 else (encode z).1)

def keys (n : ℕ) := List.finRange n ×ˢ [false,true]

theorem keys_length (n : ℕ) : (keys n).length = 2 * n := by
  simp [keys,List.length_product,Nat.mul_comm]

theorem mem_keys (e : Key n) : e ∈ keys n := by
  rcases e with ⟨x,a⟩
  cases a <;> simp [keys,List.mem_product]

def fromBits (f : Key n → Bool) : Triple n :=
  decode (univ.filter (fun x => f (x,false) = true),
    univ.filter (fun x => f (x,true) = true))

theorem fromBits_eq (sym : ∀ x y, G x y = G y x) {z : Triple n}
    (h : z ∈ triples G L b k U) : fromBits (fun e => bit e z) = z := by
  unfold fromBits
  refine Eq.trans (congrArg decode ?_) (triple_code sym h).2
  apply Prod.ext <;> ext x <;> simp [bit]

theorem separate (sym : ∀ x y, G x y = G y x) :
    HasseJump.Separates ((keys n).map bit) (triples G L b k U) := by
  intro z hz w hw same
  refine (fromBits_eq sym hz).symm.trans ((congrArg fromBits ?_).trans (fromBits_eq sym hw))
  funext e
  exact same _ (List.mem_map_of_mem (mem_keys e))

def recover (n : ℕ) (bs : List Bool) : Triple n :=
  fromBits fun e => bs.getD ((keys n).idxOf e) false

theorem recover_eq (sym : ∀ x y, G x y = G y x) {z : Triple n}
    (h : z ∈ triples G L b k U) :
    recover n ((keys n).map fun e => bit e z) = z := by
  unfold recover
  refine Eq.trans (congrArg fromBits ?_) (fromBits_eq sym h)
  funext e
  have m := List.idxOf_lt_length_iff.mpr (mem_keys e)
  rw [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem m,
    List.getElem_idxOf m,Option.map_some,Option.getD_some]

variable (count : Decisions (Key n) → ℕ)

def rank (z : Triple n) := PrefixRank.rank bit count z (keys n) []

def unrank (i : ℕ) : Option (Triple n) :=
  if i < count [] then some (recover n (PrefixRank.unrank count (keys n) [] i)) else none

theorem unrank_none (i : ℕ) : unrank count i = none ↔ count [] ≤ i := by
  simp [unrank]

/-- Record precisely the zero-branch queries during a descent. -/
def probes : List (Key n) → Decisions (Key n) → ℕ → List (Decisions (Key n))
  | [], _, _ => []
  | e :: es, p, i =>
    let q := (e,false)::p
    let t := count q
    q :: if i < t then probes es q i else probes es ((e,true)::p) (i-t)

theorem probes_length (es : List (Key n)) (p : Decisions (Key n)) (i : ℕ) :
    (probes count es p i).length = es.length ∧
    ∀ q ∈ probes count es p i, q.length ≤ p.length + es.length := by
  induction es generalizing p i with
  | nil => simp [probes]
  | cons e es ih =>
    have step (a : Bool) (j : ℕ) :
        let tail := probes count es ((e,a)::p) j
        (((e,false)::p)::tail).length = (e::es).length ∧
        ∀ q ∈ ((e,false)::p)::tail, q.length ≤ p.length + (e::es).length := by
      obtain ⟨len,lim⟩ := ih ((e,a)::p) j
      refine ⟨congrArg Nat.succ len,List.forall_mem_cons.mpr ⟨?_,?_⟩⟩
      · simp only [List.length_cons]
        omega
      intro q h
      have le := lim q h
      simp only [List.length_cons] at le ⊢
      omega
    simp only [probes]
    split
    · exact step false i
    · exact step true (i-count ((e,false)::p))

theorem probes_suffice (other : Decisions (Key n) → ℕ) (es : List (Key n))
    (p : Decisions (Key n)) (i : ℕ)
    (agree : ∀ q ∈ probes count es p i, count q = other q) :
    PrefixRank.unrank count es p i = PrefixRank.unrank other es p i := by
  induction es generalizing p i with
  | nil => rfl
  | cons e es ih =>
    simp only [probes] at agree
    obtain ⟨first,rest⟩ := List.forall_mem_cons.mp agree
    simp only [PrefixRank.unrank,← first]
    split
    · next h => rw [ite_eq_left h] at rest; rw [ih _ _ rest]
    · next h => rw [ite_eq_right h] at rest; rw [ih _ _ rest]

/-- The initial size test costs one query. Each in-range rank needs
two more probes per name, each fixing at most two bits per name. -/
def requests (i : ℕ) : List (Decisions (Key n)) :=
  [] :: if i < count [] then probes count (keys n) [] i else []

theorem requests_spec (i : ℕ) :
    (requests count i).length = (if i < count [] then 2*n+1 else 1) ∧
    (∀ q ∈ requests count i, q.length ≤ 2*n) ∧
    ∀ other : Decisions (Key n) → ℕ, (∀ q ∈ requests count i, count q = other q) →
      unrank count i = unrank other i := by
  obtain ⟨len,lim⟩ := probes_length count (keys n) [] i
  rw [keys_length] at len
  simp only [List.length_nil,zero_add,keys_length] at lim
  by_cases h : i < count []
  · rw [requests,ite_eq_left h,ite_eq_left h,List.length_cons,len,List.forall_mem_cons]
    refine ⟨rfl,⟨Nat.zero_le _,lim⟩,?_⟩
    intro other agree
    obtain ⟨first,rest⟩ := List.forall_mem_cons.mp agree
    rw [unrank,unrank,← first,probes_suffice count other _ _ _ rest]
  rw [requests,ite_eq_right h,ite_eq_right h]
  refine ⟨rfl,by simp,?_⟩
  intro other agree
  rw [unrank,unrank,← agree [] (by simp),ite_eq_right h,ite_eq_right h]

def directory : Finset (Area n) :=
  (range (count [])).image fun i => (recover n (PrefixRank.unrank count (keys n) [] i)).1

variable (sym : ∀ x y, G x y = G y x)
  (correct : ∀ p, count p = (PrefixRank.fiber bit (triples G L b k U) p).card)
include sym correct

theorem inverse :
    (∀ z ∈ triples G L b k U, rank count z < count [] ∧
      unrank count (rank count z) = some z) ∧
    ∀ i, i < count [] → ∃ z ∈ triples G L b k U, rank count z = i ∧
      unrank count i = some z := by
  obtain ⟨left,right⟩ := PrefixRank.inverse bit _ count correct (keys n) (separate sym)
  constructor
  · intro z hz
    obtain ⟨lt,eq⟩ := left z hz
    refine ⟨lt,?_⟩
    rw [unrank,rank,ite_eq_left lt,eq,recover_eq sym hz]
  intro i hi
  obtain ⟨z,hz,r,eq⟩ := right i hi
  refine ⟨z,hz,r,?_⟩
  rw [unrank,ite_eq_left hi,eq,recover_eq sym hz]

theorem directory_eq : directory count = screen G L b k U := by
  obtain ⟨left,right⟩ := inverse count sym correct
  rw [← triples_project]
  ext S
  constructor
  · intro m
    obtain ⟨i,hi,rfl⟩ := mem_image.mp m
    obtain ⟨z,hz,_,eq⟩ := right i (mem_range.mp hi)
    rw [unrank,ite_eq_left (mem_range.mp hi)] at eq
    exact mem_image.mpr ⟨z,hz,congrArg Prod.fst (Option.some.inj eq).symm⟩
  intro m
  obtain ⟨z,hz,rfl⟩ := mem_image.mp m
  obtain ⟨lt,eq⟩ := left z hz
  rw [unrank,ite_eq_left lt] at eq
  exact mem_image.mpr ⟨_,mem_range.mpr lt,congrArg Prod.fst (Option.some.inj eq)⟩

end HasseJump.Frontier.Detour.Select.Index
