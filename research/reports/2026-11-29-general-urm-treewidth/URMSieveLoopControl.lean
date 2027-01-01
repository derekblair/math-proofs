import URMSieveLoopRun

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Sieve.Loop
open Forest.Stream.Returns (Head putBit getBit)

open Spindle (cells)

def size : State → ℕ
  | .active h _ x => cells h+Shuttle.size x
  | .done h l r t => cells h+(cells l+cells r+cells t)

def listed : State → Prop
  | .active _ _ x => Shuttle.listed x.pc
  | .done .. => True

theorem step_spec {x y : State} {p : ℕ} (go : step x = some (p,y)) :
    size x ≤ size y ∧ (listed x → listed y) := by
  cases x with
  | done => cases go
  | active h a s =>
    cases e : Shuttle.step (.joint true a) s with
    | some pair =>
      obtain ⟨q,t⟩ := pair
      simp only [step,e] at go
      cases go
      exact ⟨Nat.add_le_add_left (Shuttle.grows e) _,Shuttle.step_listed e⟩
    | none =>
      obtain ⟨ks,f⟩ := h
      cases ks with
      | nil =>
        simp only [step,e,getBit] at go
        cases go
        exact ⟨le_rfl,fun _ => True.intro⟩
      | cons b bs =>
        simp only [step,e,getBit] at go
        cases go
        refine ⟨?_,fun _ => True.intro⟩
        simp only [size,Shuttle.size,cells,List.length_cons]
        omega

def after : ℕ → State → State
  | 0, s => s
  | i+1, s =>
    match step s with
    | none => s
    | some (_,t) => after i t

theorem after_listed (i : ℕ) (x : State) (ok : listed x) : listed (after i x) := by
  induction i generalizing x with
  | zero => exact ok
  | succ i ih =>
    cases e : step x with
    | none => simpa only [after,e] using ok
    | some pair =>
      obtain ⟨p,y⟩ := pair
      simp only [after,e]
      exact ih y ((step_spec e).2 ok)

def pc : State → Option (Bool × Shuttle.Point)
  | .done .. => none
  | .active _ a x => some (a,x.pc)

def controls := none :: (Shuttle.catalog.map (fun p => some (false,p)) ++
  Shuttle.catalog.map (fun p => some (true,p)))

theorem controls_length : controls.length = 2141 := by
  simp only [controls,List.length_cons,List.length_append,List.length_map,
    Shuttle.catalog_size] <;> rfl

theorem controls_mem (h : Head) (u : Reader) (i : ℕ) :
    pc (after i (wait h u false false)) ∈ controls := by
  have ok := after_listed i (wait h u false false) True.intro
  cases e : after i (wait h u false false) with
  | done => exact List.mem_cons.mpr (.inl rfl)
  | active s a x =>
    rw [e] at ok
    have mem : x.pc ∈ Shuttle.catalog := Shuttle.listed_mem ok
    apply List.mem_cons.mpr
    right
    apply List.mem_append.mpr
    cases a with
    | false => exact Or.inl (List.mem_map.mpr ⟨x.pc,mem,rfl⟩)
    | true => exact Or.inr (List.mem_map.mpr ⟨x.pc,mem,rfl⟩)

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Sieve.Loop
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Sieve.Loop.step_spec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Sieve.Loop.after_listed
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Sieve.Loop.controls_length
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Sieve.Loop.controls_mem
