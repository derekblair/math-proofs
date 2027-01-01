import MathProofs.DyadicRank.StoredRetainedRename

/-! Interpret each live address as a dual number. Literal adjoints
are omitted because all directions are supported on the input ports. -/
noncomputable section
namespace DyadicRank.StoredRetained.Lower
open StoredBit.Stream StoredLift StoredUniform
variable {I : Type} {m q r : ℕ} {d : ℕ → ZMod q}

def atSlot (d : ℕ → ZMod q) (t : Code (ZMod q)) (j : ℕ) : DualNumber (ZMod q) :=
  (values t j,flow d t j)

theorem prior {t : Code (ZMod q)} {j : ℕ} (hj : j ∈ live t) (u : Cmd (ZMod q)) :
    atSlot d (u::t) j = atSlot d t j := by
  rw [atSlot,old_value hj,flow_old hj]
  rfl

theorem dest (q : ℕ) (f : I → ℕ) (g : Tape.Gate I) (j : ℕ) :
    dst (command (q := q) f g) j = j+4 := by cases g <;> rfl

theorem fresh {t : Code (ZMod q)} (hd : ∀ j, address r ≤ j → d j = 0)
    (ht : address r ≤ cursor t) (f : I → ℕ) (g : Tape.Gate I) :
    atSlot d (command f g :: t) (cursor t+4) = Tape.eval g (atSlot d t ∘ f) := by
  have hd' := hd (cursor t+4) (ht.trans (Nat.le_add_right ..))
  apply TrivSqZeroExt.ext
  · cases g <;> simp [atSlot,command,values,dst,eval,StoredBit.Heap.result,Tape.eval] <;> rfl
  · cases g <;> simp [atSlot,command,flow,dst,recOf,differential,gains,
      Tape.eval,hd']
    · rfl
    · rename_i a b
      change _ = values t (f a)*flow d t (f b)+flow d t (f a)*values t (f b)
      ring

variable {e : I ≃ Fin m} {v : ℕ → ZMod q} {X : I → DualNumber (ZMod q)} {s : State q}

structure Match (e : I ≃ Fin m) (r : ℕ) (v d : ℕ → ZMod q)
    (X : I → DualNumber (ZMod q)) (s : State q) : Prop where
  size : s.tab.size = m
  next : cursor (s.body ++ ports v r) = s.next
  lower : address r ≤ s.next
  legal : StoredBit.Stream.legal (s.body ++ ports v r)
  spaced : StoredReuse.Machine.spaced (ports v r) s.body
  live : ∀ i, s.addr e i ∈ StoredBit.Stream.live (s.body ++ ports v r)
  value : ∀ i, atSlot d (s.body ++ ports v r) (s.addr e i) = X i

theorem Match.legal_step (h : Match e r v d X s) (g : Tape.Gate I) :
    StoredBit.Stream.legal (command (s.addr e) g :: (s.body ++ ports v r)) := by
  cases g with
  | const => exact h.legal
  | add i j | mul i j => exact ⟨h.legal,h.live i,h.live j⟩

end DyadicRank.StoredRetained.Lower
