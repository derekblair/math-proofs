import MathProofs.ATSPCore.MatchResult

/-! Static layout of one padded matching state. Functions are one-hot tables. -/
namespace ATSPCore.Chip
open Finset Circuit
variable {X V : Type} {G H : Bank X} {b B k : ℕ} {s : X → State V}
  {w : X → Hungarian.Table V} {R U : X → Finset V}

abbrev Slot (V : Type) (B : ℕ) :=
  Option (V ⊕ V ⊕ V ⊕ V ⊕ V × V ⊕ V × V × V ⊕ V × Fin (B+1) ⊕ V × Fin (B+1))

/-- Equality of slots is decided component by component. -/
instance [DecidableEq V] : DecidableEq (Slot V B) :=
  let _ : DecidableEq (V × Fin (B+1) ⊕ V × Fin (B+1)) := inferInstance
  let _ : DecidableEq (V × V × V ⊕ V × Fin (B+1) ⊕ V × Fin (B+1)) := inferInstance
  let _ : DecidableEq (V × V ⊕ V × V × V ⊕ V × Fin (B+1) ⊕ V × Fin (B+1)) := inferInstance
  let _ : DecidableEq (V ⊕ V × V ⊕ V × V × V ⊕ V × Fin (B+1) ⊕ V × Fin (B+1)) := inferInstance
  let _ : DecidableEq (V ⊕ V ⊕ V × V ⊕ V × V × V ⊕ V × Fin (B+1) ⊕ V × Fin (B+1)) := inferInstance
  let _ : DecidableEq (V ⊕ V ⊕ V ⊕ V × V ⊕ V × V × V ⊕ V × Fin (B+1) ⊕ V × Fin (B+1)) :=
    inferInstance
  let _ : DecidableEq (V ⊕ V ⊕ V ⊕ V ⊕ V × V ⊕ V × V × V ⊕ V × Fin (B+1) ⊕ V × Fin (B+1)) :=
    inferInstance
  inferInstanceAs (DecidableEq (Option _))

def observe (s : State V) : Slot V B → Prop
  | none => s.active
  | some (.inl v) => v ∈ s.D
  | some (.inr (.inl v)) => v ∈ s.L
  | some (.inr (.inr (.inl v))) => v ∈ s.t.X
  | some (.inr (.inr (.inr (.inl v)))) => v ∈ s.t.Y
  | some (.inr (.inr (.inr (.inr (.inl (v,j)))))) => s.f v = j
  | some (.inr (.inr (.inr (.inr (.inr (.inl (v,i,j))))))) => s.t.alt v i = j
  | some (.inr (.inr (.inr (.inr (.inr (.inr (.inl (v,i)))))))) => digit (s.t.d.p v) i
  | some (.inr (.inr (.inr (.inr (.inr (.inr (.inr (v,i)))))))) => digit (s.t.d.q v) i

@[reducible, macro_inline] def regs (B : ℕ) (s : X → State V) : Bank X :=
  Bank.of fun i : Slot V B => fun x => observe (s x) i

def slots (n B : ℕ) :=
  n+(n+(n+(n+(n*n+(n*(n*n)+(n*(B+1)+n*(B+1)))))))+1

lemma layout [Fintype V] : Fintype.card (Slot V B) = slots (Fintype.card V) B := by
  simp only [Slot,Fintype.card_option,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,slots]

abbrev Ready (G : Bank X) (B : ℕ) (s : X → State V) := Into (regs B s) G

@[macro_inline] def Ready.get (h : Ready G B s) (i : Slot V B) :
    Has G 0 (fun x => observe (s x) i) := Has.input (h ⟨i,rfl⟩)

@[macro_inline] def Ready.active (h : Ready G B s) : Has G 0 (fun x => (s x).active) := h.get none
@[macro_inline] def Ready.row (h : Ready G B s) (v : V) : Has G 0 (fun x => v ∈ (s x).D) :=
  h.get (some (.inl v))
@[macro_inline] def Ready.col (h : Ready G B s) (v : V) : Has G 0 (fun x => v ∈ (s x).L) :=
  h.get (some (.inr (.inl v)))
@[macro_inline] def Ready.left (h : Ready G B s) (v : V) : Has G 0 (fun x => v ∈ (s x).t.X) :=
  h.get (some (.inr (.inr (.inl v))))
@[macro_inline] def Ready.right (h : Ready G B s) (v : V) : Has G 0 (fun x => v ∈ (s x).t.Y) :=
  h.get (some (.inr (.inr (.inr (.inl v)))))
@[macro_inline] def Ready.result (h : Ready G B s) (v j : V) : Has G 0 (fun x => (s x).f v = j) :=
  h.get (some (.inr (.inr (.inr (.inr (.inl (v,j)))))))
@[macro_inline] def Ready.alt (h : Ready G B s) (v i j : V) : Has G 0 (fun x => (s x).t.alt v i = j) :=
  h.get (some (.inr (.inr (.inr (.inr (.inr (.inl (v,i,j))))))))
@[macro_inline] def Ready.p (h : Ready G B s) (v : V) : WordBits G 0 (B+1) (fun x => (s x).t.d.p v) :=
  fun i hi => h.get (some (.inr (.inr (.inr (.inr (.inr (.inr (.inl (v,⟨i,hi⟩)))))))))
@[macro_inline] def Ready.q (h : Ready G B s) (v : V) : WordBits G 0 (B+1) (fun x => (s x).t.d.q v) :=
  fun i hi => h.get (some (.inr (.inr (.inr (.inr (.inr (.inr (.inr (v,⟨i,hi⟩)))))))))

structure Data (G : Bank X) (b : ℕ) (w : X → Hungarian.Table V) (R U : X → Finset V) where
  row : ∀ i, G.At (fun x => i ∈ R x)
  col : ∀ i, G.At (fun x => i ∈ U x)
  tag : ∀ i j, Encoded G (b+1) (fun x => w x i j)

@[macro_inline] def Data.keep (d : Data G b w R U) (h : Into G H) : Data H b w R U :=
  ⟨fun i => h (d.row i),fun i => h (d.col i),
   fun i j => ⟨(d.tag i j).safe,fun t => h ((d.tag i j).port t)⟩⟩

@[macro_inline] def Data.read (d : Data G b w R U) (i j : V) :
    WordBits G 0 k (fun x => Hungarian.cost (w x) i j) :=
  read_signed (d.tag i j).bits.bound (d.tag i j).bits.read

end ATSPCore.Chip
