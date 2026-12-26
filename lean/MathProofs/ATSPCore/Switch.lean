import MathProofs.ATSPCore.MatchCompare

/-! Multiplexing and register loads, including row resets. -/
namespace ATSPCore.Chip
open Finset Circuit
open scoped Classical
variable {X V : Type} [DecidableEq V] {G H : Bank X} {b B k : ℕ} {s : X → State V}
  {w : X → Hungarian.Table V} {R U : X → Finset V}

def mux {p q u : Wire X} {i j : ℕ} (t : Has G k p) (a : Has G i q) (c : Has G j u) :
    Has G (k+i+1+(k+1+j+1)+1) (fun x => if p x then q x else u x) :=
  ((t.bin a And).bin (t.neg.bin c And) Or).convert fun x => by by_cases h : p x <;> simp [h]

@[macro_inline] def inserted {A : X → Finset V} (v u : V) (h : Has G 0 (fun x => v ∈ A x)) :
    Has G 2 (fun x => v ∈ insert u (A x)) :=
  ((Has.lit G (v = u)).bin h Or).convert (by simp)

def Writes (G : Bank X) (k B : ℕ) (s : X → State V) :=
  ∀ i : Slot V B, Has G k (fun x => observe (s x) i)

@[macro_inline] def Writes.save [Fintype V] [Emit.Enum V] (h : Writes G k B s) :
    Makes G (slots (Fintype.card V) B*k) (regs B s) :=
  (make _ h).mono (by rw [layout])

@[macro_inline] def Writes.select {p : Wire X} {z : X → State V} {i j : ℕ}
    (a : Writes G i B s) (c : Writes G j B z) (t : Has G k p) :
    Writes G (k+i+1+(k+1+j+1)+1) B (fun x => if p x then s x else z x) := by
  intro u
  exact (mux t (a u) (c u)).convert fun x => by by_cases h : p x <;> simp [h]

@[macro_inline] def reset (r : Ready G B s) (u : V) :
    Writes G 2 B (fun x => beginRow u (s x)) := by
  intro i
  rcases i with _|⟨v|v|v|v|⟨v,j⟩|⟨v,i,j⟩|⟨v,i⟩|⟨v,i⟩⟩
  · exact (Has.lit G True).mono (by decide)
  · exact inserted v u (r.row v)
  · exact (r.col v).mono (by decide)
  · exact (Has.lit G (v ∈ ({u} : Finset V))).mono (by decide)
  · exact (Has.lit G (v ∈ (∅ : Finset V))).mono (by decide)
  · exact (r.result v j).mono (by decide)
  · exact (r.result i j).mono (by decide)
  · exact (r.p v i i.isLt).mono (by decide)
  · exact (r.q v i i.isLt).mono (by decide)

end ATSPCore.Chip
