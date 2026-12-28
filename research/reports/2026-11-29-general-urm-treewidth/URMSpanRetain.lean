import URMRoomSolve
import URMRelaySolve

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Room.Span
open Routing
open Spindle (cells)
variable {n m r : ℕ} {t b : List Bool}

/-- One observation from every field and selector in this block
or the terminal pin, together with its incoming boundary. -/
def Event (x : Deck) (r j y : ℕ) : Prop :=
  if j < r then
    ∃ i p, FiveSeen x.socket x.files (instruction x.clocks x.program).1.value p ∧
      y = boundary x+r+instructionSpace x.clocks x.program i+p
  else
    ∃ i p, PairSeen x.files (pin x.clocks x.program).1.value p ∧
      y = boundary x+r+pinSpace x.clocks x.program i+p

theorem possible (x : Deck) (r j : ℕ) : ∃ y, Event x r j y := by
  by_cases h : j < r
  · obtain ⟨p,hp⟩ := five_end x.socket x.files (instruction x.clocks x.program).1.value
    simp only [Event,h,if_true]
    exact ⟨_,(0,(0,0,0),(0,0,0)),p,hp,rfl⟩
  · obtain ⟨p,hp⟩ := pair_end x.files (pin x.clocks x.program).1.value
    simp only [Event,h,if_false]
    exact ⟨_,(0,0,0),p,hp,rfl⟩

def addCuts (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => addCuts f k+f k

theorem addCuts_le (f : ℕ → ℕ) (k z : ℕ) (h : ∀ j < k, f j ≤ z) :
    addCuts f k ≤ k*z := by
  induction k with
  | zero => simp [addCuts]
  | succ k ih =>
    rw [addCuts,Nat.succ_mul]
    exact Nat.add_le_add (ih (fun j hj => h j (by omega))) (h k (by omega))

def Samples (u : Kit) (t b : List Bool) (f : ℕ → ℕ) :=
  ∀ j ≤ u.steps.length, Event (cut u t b j) u.steps.length j (f j)

/-- Retain every observed footprint, including repeated copies
of the persistent packs. Include release of the answer as well.
No reclamation across blocks is needed for this bound. Separately
count elementary selector actions against the same solve's bill. -/
def Full (n m r : ℕ) (u : Kit) (t b : List Bool) :=
  Solve n m r u t b ∧ u.steps.length = r ∧ (∃ f, Samples u t b f) ∧
    Relay.Accounted n m r u t b ∧
    ∀ f, Samples u t b f →
      let z := finalFiles u t b
      addCuts f (u.steps.length+1)+(z.files.space+cells z.out) ≤
        (r+2)*(limit n m r+extra n m r)

theorem full (tc : t.length = tapeBits n m r) (bc : b.length = bankSize n m) :
    Full n m r (kit n m r) t b := by
  let u := kit n m r
  have len : u.steps.length = r := Extent.marks_length r
  have sol : Solve n m r u t b := solve tc bc
  refine ⟨sol,len,?_,Relay.accounted n m r t b,?_⟩
  · let h := fun j => possible (cut u t b j) u.steps.length j
    exact ⟨fun j => Classical.choose (h j),fun j _ => Classical.choose_spec (h j)⟩
  · intro f samples
    let peak := limit n m r+extra n m r
    have each (j : ℕ) (hj : j < u.steps.length+1) : f j ≤ peak := by
      have h := (sol.1 j (Nat.le_of_lt_succ hj)).2
      have obs := samples j (Nat.le_of_lt_succ hj)
      unfold Event at obs
      split at obs
      · obtain ⟨i,p,seen,eq⟩ := obs
        rw [eq]
        exact h.1 i p seen
      · obtain ⟨i,p,seen,eq⟩ := obs
        rw [eq]
        exact h.2 i p seen
    have last : (finalFiles u t b).files.space+cells (finalFiles u t b).out ≤ peak := by
      refine sol.2.trans ?_
      unfold peak limit
      omega
    have sum := addCuts_le f (u.steps.length+1) peak each
    change addCuts f (u.steps.length+1)+_ ≤ (r+2)*peak
    rw [show r+2 = (u.steps.length+1)+1 by omega,Nat.succ_mul]
    exact Nat.add_le_add sum last

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Room.Span
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Room.Span.possible
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Room.Span.addCuts_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Room.Span.full
