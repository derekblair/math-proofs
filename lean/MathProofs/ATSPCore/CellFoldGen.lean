import MathProofs.ATSPCore.CellDecode
import MathProofs.ATSPCore.CellEmit

/-! Dense code for a right fold with a binary runtime arity. The last
occupied slot is the seed. Earlier slots read the next register and one
input. Two adjacent threshold bits distinguish all three slot states. -/
namespace ATSPCore.Build
open Cells Circuit Meter
variable {I C : Type} (port : ℕ → I) (f : Bool → Bool → Bool) (z : Bool)

def foldStep (j : ℕ) : Instruction I := ⟨.input (port j), .localBit 0, f⟩
def foldSeed (z : Bool) : Instruction I := ⟨.low, .low, fun _ _ => z⟩

def foldOps (n : ℕ) :=
  (List.range n).map (foldStep port f) ++ [foldSeed (I := I) z]

lemma fold_order (n : ℕ) : ordered (foldOps port f z n) := by
  unfold foldOps
  induction List.range n with
  | nil => exact ⟨trivial, trivial, trivial⟩
  | cons j l ih =>
    exact ⟨ih, trivial, by simp [foldStep, Pin.valid]⟩

def foldNet (n : ℕ) : Net I Unit where
  ops := foldOps port f z n
  read _ := .localBit 0
  ok := fold_order port f z n
  valid _ := by simp [Pin.valid, foldOps]

theorem fold_value (n : ℕ) (x : I → Bool) :
    (foldNet port f z n).run x () =
      (List.range n).foldr (fun j a => f (x (port j)) a) z := by
  unfold Net.run foldNet foldOps
  dsimp only
  induction List.range n with
  | nil => rfl
  | cons j l ih =>
    change f (x (port j)) _ = f (x (port j)) _
    rw [← ih]
    rfl

lemma fold_slot (n j : ℕ) :
    (foldNet port f z n).ops[j]? =
      if j < n then some (foldStep port f j) else
      if j = n then some (foldSeed z) else none := by
  change (foldOps port f z n)[j]? = _
  unfold foldOps
  split
  · rw [List.getElem?_append_left (by simp; omega)]
    simp [*]
  · rw [List.getElem?_append_right (by simp; omega)]
    simp only [List.length_map, List.length_range]
    split
    · subst j; simp
    · exact List.getElem?_eq_none (by simp; omega)

variable [DecidableEq I] {k : ℕ}

def gateBit (op : Instruction I) : Opcode I k → Bool
  | none => true
  | some (.inl (a,b)) => op.table a b
  | some (.inr (false,x)) => addrOf op.a x
  | some (.inr (true,x)) => addrOf op.b x

lemma gateBit_eq (op : Instruction I) (x : Opcode I k) :
    gateBit op x = Meter.line k op x := by
  match x with
  | none | some (.inl _) => rfl
  | some (.inr (false,_)) | some (.inr (true,_)) => exact (address_eq ..).symm

def slotIndex : Code I Unit k → ℕ
  | .inl (j,_) => j.val
  | .inr _ => 0

def foldBit : Code I Unit k → Bool → Bool → Bool
  | .inl (j,x), active, prev =>
    if active then gateBit (foldStep port f j.val) x
    else if j.val = 0 ∨ prev then gateBit (foldSeed z) x else false
  | .inr (_,x), _, _ => addrOf (.localBit 0) x

lemma foldBit_eq (n : ℕ) (x : Code I Unit k) :
    foldBit port f z x (decide (slotIndex x < n)) (decide (slotIndex x - 1 < n)) =
      image k (foldNet port f z n) x := by
  rcases x with ⟨j,x⟩ | ⟨o,x⟩
  · simp only [image, fold_slot, foldBit, slotIndex, gateBit_eq]
    split_ifs <;> first | rfl | simp_all
    rcases ‹_ ∨ _› with h | h
    · omega
    · have := of_decide_eq_true h
      omega
  · exact (image_output (foldNet port f z n) k o x).symm

variable [Fintype I] [Emit.Enum I]

abbrev FoldRoom (I : Type) (k : ℕ) := (ℕ ⊕ Unit) ⊕ Code I Unit (k+1)

def threshold (j : ℕ) : FoldRoom I k := .inl (.inl (2*j))

def foldWriter (k : ℕ) : Cmd (FoldRoom I k) :=
  each (Emit.Enum.items (Atom I Unit (k+1))) fun a =>
    .gate (foldBit port f z (codeOf a)) (threshold (slotIndex (codeOf a)))
      (threshold (slotIndex (codeOf a) - 1)) (.inr (codeOf a))

/-- Input bits occupy the threshold bank at odd indices, workspace at even indices. -/
def foldGen (k w : ℕ) : Cmd (FoldRoom I k) :=
  .seq (binaryCmd (fun i => .inl (.inl (2*i))) (.inl (.inr ())) (k+1)
    ((List.range w).map fun i => .inl (.inl (2*i+1)))) (foldWriter port f z k)

theorem foldGen_size (k w : ℕ) :
    (foldGen port f z k w).size ≤ 2*(k+1)+1 + w*(4*(k+1)+2) +
      2*netSize (Fintype.card I) 1 (k+1) + 2 := by
  unfold foldGen foldWriter
  simp only [Cmd.size, size_each_gate, Emit.Enum.count, atom_count, Fintype.card_unit]
  have h := size_binary (A := FoldRoom I k) (fun i => .inl (.inl (2*i))) (.inl (.inr ())) (k+1)
    ((List.range w).map fun i => .inl (.inl (2*i+1)))
  rw [List.length_map, List.length_range] at h
  omega

def arityBits (I : Type) (k w : ℕ) : List (FoldRoom I k) :=
  (List.range w).map fun i => .inl (.inl (2*i+1))

theorem foldGen_run (k w : ℕ) (s : Store (FoldRoom I k))
    (n : ℕ) (hn : number ((arityBits I k w).map s) = n) (fit : n ≤ k) :
    ∃ s' t, Runs (foldGen port f z k w) s s' t ∧
      t ≤ k+1 + w*(2*(k+1)) + netSize (Fintype.card I) 1 (k+1) ∧
      (∀ x, s' (.inr x) = image (k+1) (foldNet port f z n) x) ∧
      (∀ i, s' (.inl (.inl (2*i+1))) = s (.inl (.inl (2*i+1)))) ∧
      (foldNet port f z n).ops.length ≤ k+1 := by
  let carry : FoldRoom I k := .inl (.inr ())
  have inj : ∀ i j, threshold (I := I) (k := k) i = threshold j → i = j := by
    simp [threshold]
  have lanes : ∀ a ∈ arityBits I k w, Lane threshold carry a := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    exact ⟨inj, fun _ => by simp [threshold, carry],
      fun j => by simp [threshold]; omega, by simp [carry]⟩
  obtain ⟨u,t,run,ht,val,keep⟩ := binary_run (k+1) inj _ lanes s
  rw [hn] at val
  simp only [arityBits, List.length_map, List.length_range] at ht
  obtain ⟨v,wr,out,far⟩ := each_gates (Emit.Enum.items (Atom I Unit (k+1)))
    (fun a => foldBit port f z (codeOf a)) (fun a => threshold (slotIndex (codeOf a)))
    (fun a => threshold (slotIndex (codeOf a) - 1))
    (fun a => (Sum.inr (codeOf a) : FoldRoom I k)) Emit.Enum.nodup
    (fun _ _ _ _ ne => ⟨fun h => ne (codeOf_inj (Sum.inr.inj h)),
      by simp [threshold], by simp [threshold]⟩) u
  refine ⟨v,_,run.seq wr,?_,fun x => ?_,fun i => ?_,?_⟩
  · rw [Emit.Enum.count, atom_count, Fintype.card_unit]
    omega
  · have h := out (atomOf x) (Emit.Enum.full _)
    rw [codeOf_atomOf] at h
    have hj : slotIndex x < k+1 := by
      rcases x with ⟨j,_⟩ | _
      · exact j.isLt
      · exact Nat.zero_lt_succ _
    rw [h, val _ hj, val _ (by omega), foldBit_eq]
  · rw [far _ (fun _ _ => by simp)]
    exact keep _ (fun j _ => by simp [threshold]; omega) (by simp [carry])
  · simpa [foldNet, foldOps] using fit

theorem foldGen_uses (k w : ℕ) {Q : FoldRoom I k → Prop}
    (row : ∀ i < k+1, Q (threshold i)) (carry : Q (.inl (.inr ())))
    (word : ∀ i < w, Q (.inl (.inl (2*i+1)))) (code : ∀ x, Q (.inr x)) :
    (foldGen port f z k w).Uses Q := by
  refine ⟨uses_binary row carry _ ?_, uses_each.mpr ?_⟩
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    exact word i (List.mem_range.mp hi)
  · intro a _
    have bound (x : Code I Unit (k+1)) : slotIndex x < k+1 := by
      rcases x with ⟨j,_⟩ | _
      · exact j.isLt
      · exact Nat.zero_lt_succ _
    exact ⟨row _ (bound (codeOf a)), row _ (Nat.lt_of_le_of_lt
      (Nat.sub_le _ _) (bound (codeOf a))), code _⟩

end ATSPCore.Build
