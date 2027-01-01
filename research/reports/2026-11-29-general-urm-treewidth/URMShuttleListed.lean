import URMShuttleCatalog

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Shuttle
open Forest.Stream.Returns (Head putBit getBit)

def listed (p : Point) : Prop :=
  match p with
  | .right k => ∀ q ∈ script k, q ∈ catalog
  | .applyGate t => ∀ q ∈ branch t, q ∈ catalog
  | _ => True

theorem root_listed (o : Mode) (x c : Bool) : listed (.right (root o x c)) := by
  intro q h
  apply List.mem_append.mpr
  right
  apply List.mem_flatMap.mpr
  refine ⟨o,mem_modes o,?_⟩
  cases x <;> cases c <;> simp only [scripts,List.mem_append] <;> tauto

theorem reply_listed {k : Option Bool → Logic} (ok : listed (.right k)) (v : Option Bool) :
    listed (.applyGate (k v)) := by
  simp only [listed] at ok ⊢
  intro q h
  apply ok
  simp only [script,List.mem_cons,List.mem_append]
  cases v with
  | none => exact Or.inr (.inl h)
  | some b => cases b <;> tauto

theorem gate_listed {g : Mill.Op} {x y : Bool} {k : Bool → Logic}
    (ok : listed (.applyGate (.gate g x y k))) :
    listed (.applyGate (k (Mill.bitOp g x y))) := by
  simp only [listed] at ok ⊢
  intro q h
  apply ok
  rw [branch]
  exact List.mem_cons.mpr (.inr h)

theorem listed_mem {p : Point} (ok : listed p) : p ∈ catalog := by
  cases p with
  | right k =>
    simp only [listed] at ok
    apply ok
    rw [script]
    exact List.mem_cons.mpr (.inl rfl)
  | applyGate t =>
    simp only [listed] at ok
    apply ok
    cases t <;> rw [branch] <;> exact List.mem_cons.mpr (.inl rfl)
  | read c | deliver c | done c =>
    apply List.mem_append.mpr
    left
    cases c <;> simp [controls]
  | selectOp x c | give x c =>
    apply List.mem_append.mpr
    left
    cases x <;> cases c <;> simp [controls]

theorem step_listed {o : Mode} {s v : Frame} {p : ℕ} (go : step o s = some (p,v))
    (ok : listed s.pc) : listed v.pc := by
  obtain ⟨pc,⟨l,f⟩,⟨r,g⟩,⟨t,h⟩⟩ := s
  cases pc with
  | done => cases go
  | read => cases l <;> simp only [step,getBit] at go <;> cases go <;> exact True.intro
  | deliver => cases t <;> simp only [step,getBit] at go <;> cases go <;> exact True.intro
  | give => simp only [step] at go; cases go; exact True.intro
  | selectOp x c => simp only [step] at go; cases go; exact root_listed o x c
  | right k =>
    cases r with
    | nil => simp only [step,getBit] at go; cases go; exact reply_listed (k:=k) ok none
    | cons y ys =>
      simp only [step,getBit] at go
      cases go
      exact reply_listed (k:=k) ok (some y)
  | applyGate a =>
    cases a with
    | save => simp only [step] at go; cases go; exact True.intro
    | gate op x y k =>
      simp only [step] at go
      cases go
      exact gate_listed (g:=op) (x:=x) (y:=y) (k:=k) ok

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Shuttle
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Shuttle.root_listed
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Shuttle.reply_listed
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Shuttle.gate_listed
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Shuttle.listed_mem
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Shuttle.step_listed
