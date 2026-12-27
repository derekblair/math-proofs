import URMCodePacket
import URMCodeBounded

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen
variable {b q d : ℕ} {E : Type} [Fintype E] [DecidableEq E]
    (a : Fin b → Bool) (f : Fin q ≃ E) (A : Finset (Code (Pins a E)))

/-- A certificate about the stream prefix. The eventual reader takes
only the bits as data. Membership and the witnesses here are erased. -/
def AdmittedTape (d : ℕ) (bits : List Bool) :=
  ∃ (cs : List ↥A) (s : List Bool), bits = framed a f d (cs.map Subtype.val) ++ s

theorem admitted_tail (s : List Bool) (ok : AdmittedTape a f A d (true::s)) :
    Carries a f A (takeWords (b+q) d s).value ∧
      AdmittedTape a f A d (takeWords (b+q) d s).rest := by
  obtain ⟨cs,t,h⟩ := ok
  cases cs with
  | nil => simp [framed,marked] at h
  | cons c cs =>
    rw [List.map_cons,framed_cons,List.cons_append,List.append_assoc] at h
    have eq := (List.cons.inj h).2
    rw [eq,takeWords_eq]
    exact ⟨⟨c,rfl⟩,cs,t,rfl⟩

structure Decoded (α : Type) where
  codes : List α
  rest : List Bool
  reads : ℕ
  control : ℕ

/-- Recover the typed head at the same step that reads the record.
There is no pass over a separate list to restore membership. -/
def readPassing (fit : Fintype.card (Pins a E) < 2^d) :
    (bits : List Bool) → AdmittedTape a f A d bits → Decoded ↥A
  | [], _ => ⟨[],[],0,0⟩
  | false::s, _ => ⟨[],s,1,1⟩
  | true::s, ok =>
    let h := takeWords (b+q) d s
    let valid := admitted_tail a f A s ok
    let t := readPassing fit h.rest valid.2
    ⟨asMember a f A fit h.value valid.1 :: t.codes,t.rest,t.reads+h.reads+1,t.control+1⟩
termination_by bits _ => bits.length
decreasing_by exact takeWords_shorter (b+q) d s

theorem readPassing_eq (fit : Fintype.card (Pins a E) < 2^d)
    (cs : List ↥A) (s bits : List Bool) (ok : AdmittedTape a f A d bits)
    (eq : bits = framed a f d (cs.map Subtype.val) ++ s) :
    readPassing a f A fit bits ok =
      ⟨cs,s,streamSize (b+q) d cs.length,cs.length+1⟩ := by
  induction cs generalizing bits with
  | nil =>
    change bits = false::s at eq
    subst bits
    rw [readPassing]
    simp [streamSize]
  | cons c cs ih =>
    rw [List.map_cons,framed_cons,List.cons_append,List.append_assoc] at eq
    subst bits
    let tail := framed a f d (cs.map Subtype.val) ++ s
    let u := payload (encodeStrip d (layout a f) c.val) ++ tail
    let h := takeWords (b+q) d u
    have good := admitted_tail a f A u ok
    have read := takeWords_eq a f d c.val tail
    have value : h.value = fields a f d c.val := congrArg Packet.value read
    have head := asMember_eq a f A fit h.value good.1 c value
    have rest : h.rest = tail := congrArg Packet.rest read
    have count : h.reads = (b+q)*d := congrArg Packet.reads read
    have more := ih h.rest good.2 rest
    rw [readPassing]
    change Decoded.mk (asMember a f A fit h.value good.1 ::
      (readPassing a f A fit h.rest good.2).codes)
      (readPassing a f A fit h.rest good.2).rest
      ((readPassing a f A fit h.rest good.2).reads+h.reads+1)
      ((readPassing a f A fit h.rest good.2).control+1) = _
    rw [more,head,count,List.length_cons,streamSize_succ]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.admitted_tail
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.readPassing_eq
