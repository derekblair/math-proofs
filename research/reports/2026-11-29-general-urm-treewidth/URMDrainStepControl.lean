import URMDrainStepClose
import URMShuttlePrefix

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.DrainStep
open Forest.Stream.Returns (Head getBit)

open Spindle (cells)

def size : State → ℕ
  | .active x => Shuttle.size x
  | .first l r t | .second l r t | .halt _ l r t => cells l+cells r+cells t

def listed : State → Prop
  | .active x => Shuttle.listed x.pc
  | _ => True

theorem step_spec {x y : State} {p : ℕ} (go : step x = some (p,y)) :
    size x ≤ size y ∧ (listed x → listed y) := by
  cases x with
  | halt => cases go
  | first l r t =>
    obtain ⟨xs,f⟩ := r
    cases xs <;> simp only [step,getBit] at go <;> cases go <;>
      refine ⟨?_,fun _ => True.intro⟩ <;>
      simp only [size,cells,List.length_cons] <;> omega
  | second l r t =>
    obtain ⟨xs,f⟩ := t
    cases xs <;> simp only [step,getBit] at go <;> cases go <;>
      refine ⟨?_,fun _ => True.intro⟩ <;>
      simp only [size,clearLeft,Shuttle.size,cells,List.length_cons] <;> omega
  | active x =>
    cases e : Shuttle.step .subtract x with
    | some pair =>
      obtain ⟨q,v⟩ := pair
      simp only [step,e] at go
      cases go
      exact ⟨Shuttle.grows e,Shuttle.step_listed e⟩
    | none =>
      obtain ⟨pc,⟨xs,f⟩,r,t⟩ := x
      cases xs <;> simp only [step,e,getBit] at go <;> cases go <;>
        refine ⟨?_,fun _ => True.intro⟩ <;>
        simp only [size,clearLeft,Shuttle.size,cells,List.length_cons] <;> omega

def after : ℕ → State → State
  | 0, x => x
  | i+1, x =>
    match step x with
    | none => x
    | some (_,y) => after i y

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

inductive Location where
  | first
  | second
  | active (pc : Shuttle.Point)
  | halt (carry : Bool)

def pc : State → Location
  | .first .. => .first
  | .second .. => .second
  | .active x => .active x.pc
  | .halt c .. => .halt c

def controls : List Location :=
  [.first,.second,.halt false,.halt true] ++ Shuttle.catalog.map Location.active

theorem controls_length : controls.length = 1074 := by
  simp only [controls,List.length_append,List.length_cons,List.length_nil,List.length_map,
    Shuttle.catalog_size] <;> rfl

theorem controls_mem (x : State) (ok : listed x) (i : ℕ) : pc (after i x) ∈ controls := by
  have mem := after_listed i x ok
  apply List.mem_append.mpr
  cases e : after i x with
  | first | second => left; simp [pc]
  | halt c => left; cases c <;> simp [pc]
  | active y =>
    rw [e] at mem
    right
    exact List.mem_map.mpr ⟨y.pc,Shuttle.listed_mem mem,rfl⟩

theorem finite_control :
    ∃ cs : List Location, cs.length = 1074 ∧
      ∀ (l r t : Head) (k : List Bool) (c : Bool) (i : ℕ),
        pc (after i (start l r k)) ∈ cs ∧ pc (after i (.first l r t)) ∈ cs ∧
        pc (after i (clearLeft c l r t)) ∈ cs :=
  ⟨controls,controls_length,fun l r t k c i =>
    ⟨controls_mem (start l r k) True.intro i,controls_mem (.first l r t) True.intro i,
     controls_mem (clearLeft c l r t) True.intro i⟩⟩

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.DrainStep
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.DrainStep.step_spec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.DrainStep.after_listed
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.DrainStep.controls_length
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.DrainStep.controls_mem
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.DrainStep.finite_control
