import MathProofs.ATSPCore.Tools

/-! Bit interface shared by the matcher and the path table. Job and
its numerical promises are used to specify an input, never as run-time ports. -/
noncomputable section
namespace ATSPCore.Meter
open Finset Circuit
open scoped Classical
variable {V I X Y : Type} {b L k m n a t u p q w : ℕ}

structure Packet (V I : Type) (b : ℕ) where
  data : Address V I (b+1) → Bool
  direct : V → V → Bool

def Job.packet (j : Job V I b) : Packet V I b :=
  ⟨fields j.data,fun x y => decide (j.N.direct x y)⟩

instance : Coe (Job V I b) (Packet V I b) := ⟨Job.packet⟩

def Packet.roads (d : Packet V I b) (B : Finset (V × V)) : RoadPort V b → Bool
  | (x,y,.inl false) => d.direct x y
  | (x,y,.inl true) => decide ((x,y) ∈ B)
  | (x,y,.inr i) => d.data (.inl (x,y,i))

theorem packet_roads (j : Job V I b) (B : Finset (V × V)) :
    j.packet.roads B = roadInput (b := b) (I := I) ⟨j.N,B,j.bound⟩ := by
  funext ⟨x,y,i⟩
  rcases i with (f|i)
  · cases f <;> rfl
  rfl

end ATSPCore.Meter
