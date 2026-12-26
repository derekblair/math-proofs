import URMPartialBuckets

namespace URMForestLift.Reduction
open Finset

/-- The log pays exactly once per removed vertex, including isolated
vertices, regardless of the choices of strongest incidences. -/
theorem Trace.log_card {E V W : Type} [LinearOrder E] [LinearOrder V] [LinearOrder W]
    {w : E → W} {B : Finset V} {g r : Tree E V} {l : List (V × Option E)}
    (tr : Trace w B g l r) : l.length + r.vertices.card = g.vertices.card := by
  induction tr with
  | stop => simp
  | @alone t x l r hc hx h tail ih =>
    have hx' : x ∈ candidates t B := hx.symm ▸ min'_mem _ hc
    have hv := (mem_sdiff.mp (mem_filter.mp hx').1).1
    change l.length + r.vertices.card = (t.vertices.erase x).card at ih
    rw [List.length_cons]
    have := card_erase_add_one hv
    omega
  | @step t x y i l r hc hx h pick hi ends tail ih =>
    have hx' : x ∈ candidates t B := hx.symm ▸ min'_mem _ hc
    have hv := (mem_sdiff.mp (mem_filter.mp hx').1).1
    change l.length + r.vertices.card = (t.vertices.erase x).card at ih
    rw [List.length_cons]
    have := card_erase_add_one hv
    omega

namespace Summary.Bits.Program
open URMChoice URMTreewidth
variable {b n m : ℕ} {R : Type} [CommRing R]

theorem incoming_good (X : R) (t : Tree b) : Sound (incoming (compile X t)) := by
  intro p hp
  have mem : p.1 ∈ (table (compile X t)).map Prod.fst := by
    rw [table_incoming,keys_collect]
    exact List.mem_map.mpr ⟨p,hp,rfl⟩
  obtain ⟨q,hq,eq⟩ := List.mem_map.mp mem
  rw [← eq]
  exact table_good X t q hq

theorem perm_bound (hn : n ≤ 3*b) :
    Fintype.card (Equiv.Perm (Fin n)) ≤ (4*b+2)^(3*b) := by
  have inc : Function.Injective (fun e : Equiv.Perm (Fin n) => (⇑e : Fin n → Fin n)) :=
    fun _ _ eq => Equiv.ext (congrFun eq)
  have le := Fintype.card_le_of_injective _ inc
  rw [Fintype.card_fun,Fintype.card_fin] at le
  exact le.trans ((Nat.pow_le_pow_left (show n ≤ 4*b+2 by omega) n).trans
    (Nat.pow_le_pow_right (by omega) hn))

/-- All row candidates in the correct dimensions, times both
permutation domains of the sameKey decision for each candidate. -/
def keyTrials (u : State b) :=
  Fintype.card (Row b u.1 u.2.1 × Equiv.Perm (Fin u.1) × Equiv.Perm (Fin u.2.1))

def keyLimit (b : ℕ) := (4*b+2)^(21*b)

theorem key_bound (u : State b) (h : Good u) : keyTrials u ≤ keyLimit b := by
  have product_card (A B C : Type) [Fintype A] [Fintype B] [Fintype C] :
      Fintype.card (A × B × C) = Fintype.card A * (Fintype.card B * Fintype.card C) := by
    rw [Fintype.card_prod,Fintype.card_prod]
  rw [keyTrials,product_card]
  have le := Nat.mul_le_mul (layer_bound h.2.1 h.2.2.1)
    (Nat.mul_le_mul (perm_bound h.2.1) (perm_bound h.2.2.1))
  rw [← pow_add _ (3*b) (3*b),← pow_add,show 15*b + (3*b+3*b) = 21*b by omega] at le
  exact le

def cutLimit (b : ℕ) := (7*b+1) * 2^(7*b+1)

theorem cut_bound {v e : ℕ} (hv : v ≤ 7*b+1) (he : e ≤ 7*b+1) :
    e * Fintype.card (Fin v → Bool) ≤ cutLimit b := by
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
  exact Nat.mul_le_mul he (Nat.pow_le_pow_right (by decide) hv)

/-- The three numbered scans in order: forgetting with a fresh name,
introducing an active edge, joining two private blocks. -/
theorem scan_domains (u v : State b) (hu : Good u) (hv : Good v) :
    u.2.1 * Fintype.card (RowJoin.V b u.1 1 → Bool) ≤ cutLimit b ∧
    (u.2.1+1) * Fintype.card (RowJoin.V b u.1 0 → Bool) ≤ cutLimit b ∧
    (u.2.1+v.2.1) * Fintype.card (RowJoin.V b u.1 v.1 → Bool) ≤ cutLimit b := by
  have a := hu.2.1
  have c := hu.2.2.1
  have d := hv.2.1
  have f := hv.2.2.1
  refine ⟨?_,?_,?_⟩ <;> apply cut_bound <;> omega

/-- One exhaustive cut budget per raw attempt, a full key search per
emission (also charged on identity branches), and the actual key
comparisons of collection. Units are predicate trials, not CPU steps. -/
def searchTrials (X : R) (t : Tree b) :=
  localVisits X t * cutLimit b + charge (incoming (compile X t)) keyTrials + collectionTests X t

def searchLimit (b : ℕ) := attempts b * (cutLimit b + keyLimit b + states b)

theorem search_bound (X : R) (t : Tree b) : searchTrials X t ≤ searchLimit b := by
  rw [searchTrials,searchLimit,mul_add,mul_add]
  refine Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ (localVisits_le X t)) ?_)
    (collection_bound X t)
  exact (charge_le _ _ _ (incoming_good X t) key_bound).trans
    (Nat.mul_le_mul_right _ (incoming_length X t))

theorem scheduled_search {V : Type} [DecidableEq V] (X : R) (a : Input V)
    (t : ℕ) (td : NiceTD V) :
    total (searchTrials X) (instructions a t td) ≤ td.nodeCount * searchLimit (t+1) := by
  simpa only [instructions,schedule_nodes] using
    total_bound _ _ (search_bound X) (instructions a t td)

end Summary.Bits.Program
end URMForestLift.Reduction
#print axioms URMForestLift.Reduction.Trace.log_card
#print axioms URMForestLift.Reduction.Summary.Bits.Program.incoming_good
#print axioms URMForestLift.Reduction.Summary.Bits.Program.perm_bound
#print axioms URMForestLift.Reduction.Summary.Bits.Program.key_bound
#print axioms URMForestLift.Reduction.Summary.Bits.Program.cut_bound
#print axioms URMForestLift.Reduction.Summary.Bits.Program.scan_domains
#print axioms URMForestLift.Reduction.Summary.Bits.Program.search_bound
#print axioms URMForestLift.Reduction.Summary.Bits.Program.scheduled_search
