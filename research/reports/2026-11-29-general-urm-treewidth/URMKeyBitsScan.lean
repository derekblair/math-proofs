import URMKeyBitsEquality

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.KeyBits
open Routing URMChoice Assembly
variable {b : ℕ} {V R : Type} {n m : ℕ}

/-- Price exactly the comparisons up to and including the first hit. -/
def scanGates (k : State b) : List (State b) → ℕ
  | [] => 0
  | j::xs =>
    let a := equalKey k j
    if a.value then a.gates else scanGates k xs + a.gates

theorem scan_bound (k : State b) (hk : Good k) (xs : Rows (State b) R) :
    scanGates k (xs.map Prod.fst) ≤ probes k xs * gateLimit b := by
  induction xs with
  | nil => simp [scanGates,probes]
  | cons p ps ih =>
    obtain ⟨j,y⟩ := p
    have le := equalKey_bound k j hk
    by_cases e : k = j
    · simp only [List.map_cons,scanGates,if_pos ((equalKey_iff k j).mpr e),
        probes,if_pos e,one_mul]
      exact le
    · have miss : (equalKey k j).value ≠ true := fun h => e ((equalKey_iff k j).mp h)
      simp only [List.map_cons,scanGates,if_neg miss,probes,if_neg e,Nat.succ_mul]
      exact Nat.add_le_add ih le

def collectGates [CommRing R] : Rows (State b) R → ℕ
  | [] => 0
  | (k,_)::xs => collectGates xs + scanGates k ((collect xs).map Prod.fst)

theorem collect_bound [CommRing R] (xs : Rows (State b) R) (h : Sound xs) :
    collectGates xs ≤ comparisons xs * gateLimit b := by
  induction xs with
  | nil => simp [collectGates,comparisons]
  | cons p ps ih =>
    obtain ⟨k,x⟩ := p
    have hk : Good k := h (k,x) (by simp)
    have tail : Sound ps := fun y hy => h _ (List.mem_cons_of_mem _ hy)
    rw [collectGates,comparisons,add_mul]
    exact Nat.add_le_add (ih tail) (scan_bound k hk _)

/-- The root test uses the same bit predicate in query-first order. -/
def lookupRoot (k : State b) : Table (State b) V m → Output (Source V m)
  | [] => ⟨.off,0⟩
  | (j,x)::xs =>
    let a := equalKey k j
    if a.value then ⟨x,a.gates⟩ else
      let z := lookupRoot k xs
      ⟨z.value,z.gates+a.gates⟩

theorem lookupRoot_spec (k : State b) (xs : Table (State b) V m) :
    lookupRoot k xs = ⟨rootRef k xs,scanGates k (xs.map Prod.fst)⟩ := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨j,x⟩ := p
    by_cases h : k = j
    · subst j
      simp [lookupRoot,equalKey_iff,scanGates,rootRef]
    · simp [lookupRoot,equalKey_iff,scanGates,rootRef,h,Ne.symm h,ih]

theorem paired_keys {K A B : Type} {rel : A → B → Prop}
    {xs : List (K × A)} {ys : List (K × B)} (g : Pairs rel xs ys) :
    xs.map Prod.fst = ys.map Prod.fst := by
  induction g with
  | nil => rfl
  | cons _ _ _ ih => simp only [List.map_cons,ih]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.KeyBits
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.KeyBits.scan_bound
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.KeyBits.collect_bound
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.KeyBits.lookupRoot_spec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.KeyBits.paired_keys
