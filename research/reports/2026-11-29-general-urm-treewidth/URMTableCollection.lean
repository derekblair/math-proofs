import URMTableStack
import URMProducerCost

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape
open KeyBits KeyBits.Canon Linker.Producer URMChoice Assembly
variable {b : ℕ} {R : Type} [CommRing R]

/-- One push and pop per raw row. Only the dimensions of the
canonical key matter when pricing these unnormalized fields. -/
theorem raw_marked (u : State b) (h : Good (labelOf u)) :
    (encodeKey u).length+1 + ((encodeKey u).length+1) ≤ transfers b ∧
    tagChecks (payload u)+1 ≤ insertTests b := by
  obtain ⟨bits,tests⟩ := marked_bounds (labelOf u) h
  have same : (encodeKey (labelOf u)).length = (encodeKey u).length := by
    simp only [encodeKey,tag_length,List.length_ofFn] <;> rfl
  rw [same] at bits
  refine ⟨by omega,?_⟩
  exact (Nat.le_succ _).trans ((Nat.le_add_right _ _).trans tests)

/-- The first position pays for both initial stops and the terminal
pop. Each row has one stack position and a reserve for a miss at
the stop. Charge the comparisons actually performed on the suffix. -/
def work (xs : Rows (State b) R) := 1 + 2*xs.length + comparisons xs

theorem gather_bound (xs : Rows (State b) R) (h : Sound (mapKeys labelOf xs)) :
    let a := gatherTape (xs.map Prod.fst)
    let p := work (mapKeys labelOf xs)
    a.traffic ≤ p * transfers b ∧ a.control ≤ p * insertTests b := by
  induction xs with
  | nil =>
    simp only [mapKeys,List.map_nil,gather_nil,work,comparisons,List.length_nil,
      mul_zero,add_zero,one_mul,transfers,keyWidth,insertTests,decisions]
    constructor <;> omega
  | cons p ps ih =>
    obtain ⟨u,x⟩ := p
    let ys := mapKeys labelOf ps
    have cons : mapKeys labelOf ((u,x)::ps) = (labelOf u,x)::ys := rfl
    rw [cons] at h
    have hu : Good (labelOf u) := h (labelOf u,x) (by simp)
    have tail : Sound ys := fun y hy => h y (List.mem_cons_of_mem _ hy)
    obtain ⟨tb,tc⟩ := ih tail
    obtain ⟨rb,rc⟩ := raw_marked u hu
    obtain ⟨pb,pc⟩ := place_bound (labelOf u) hu (collect ys) (sound_collect tail)
    have stored : (gatherTape (ps.map Prod.fst)).value = pack ((collect ys).map Prod.fst) := by
      rw [(gather_eq _).1,distinct_spec] <;> rfl
    have step : work ((labelOf u,x)::ys) = work ys + 1 + (probes (labelOf u) (collect ys)+1) := by
      simp only [work,List.length_cons,comparisons]
      omega
    simp only [List.map_cons,gather_cons,cons,step,stored]
    simp only [add_mul,one_mul] at pb pc ⊢
    change (gatherTape (ps.map Prod.fst)).traffic ≤ work ys * transfers b at tb
    change (gatherTape (ps.map Prod.fst)).control ≤ work ys * insertTests b at tc
    constructor <;> omega

def collectionLimit (b : ℕ) := 4 * 2^(attemptBits b + attemptBits b)

theorem work_limit (X : R) (t : Tree b) :
    work (incoming (compile X t)) ≤ collectionLimit b := by
  have count := (incoming_length X t).trans (attempts_power b)
  have len := count.trans (Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.le_add_right (attemptBits b) (attemptBits b)))
  have cmp : comparisons (incoming (compile X t)) ≤ 2^(attemptBits b + attemptBits b) := by
    rw [pow_add]
    exact (collection_bound X t).trans (Nat.mul_le_mul (attempts_power b) (states_attempt_power b))
  have pos : 0 < 2^(attemptBits b + attemptBits b) := by positivity
  unfold work collectionLimit
  omega

theorem collection_bound_raw (m : ℕ) (t : Tree b) :
    let a := gatherTape (rawStates m t)
    a.traffic ≤ collectionLimit b * transfers b ∧
    a.control ≤ collectionLimit b * insertTests b := by
  let X := (base m : Word m)
  have good : Sound (mapKeys labelOf (rawRows X t)) := by
    rw [incoming_labels]
    exact incoming_good X t
  have price := gather_bound (rawRows X t) good
  rw [incoming_labels] at price
  exact ⟨price.1.trans (Nat.mul_le_mul_right _ (work_limit X t)),
    price.2.trans (Nat.mul_le_mul_right _ (work_limit X t))⟩

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.raw_marked
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.gather_bound
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.work_limit
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.collection_bound_raw
