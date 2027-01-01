import URMCodePassing

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen
variable {α : Type} {b q d : ℕ} {E : Type} [Fintype E] [DecidableEq E]
    (a : Fin b → Bool) (f : Fin q ≃ E) (A : Finset (Code (Pins a E)))

/-- Consume the newest admitted code first. No operation waits for
the rest of the stack to return, even when the trial rejects. -/
def popPassing (step : ↥A → α → α) (fit : Fintype.card (Pins a E) < 2^d) :
    (bits : List Bool) → AdmittedTape a f A d bits → α → ℕ → ℕ → Folded α
  | [], _, acc, n, k => ⟨acc,[],n,k⟩
  | false::s, _, acc, n, k => ⟨acc,s,n+1,k+1⟩
  | true::s, ok, acc, n, k =>
    let h := takeWords (b+q) d s
    let valid := admitted_tail a f A s ok
    let x := asMember a f A fit h.value valid.1
    popPassing step fit h.rest valid.2 (step x acc) (n+h.reads+1) (k+1)
termination_by bits _ _ _ _ => bits.length
decreasing_by exact takeWords_shorter (b+q) d s

theorem popPassing_eq (step : ↥A → α → α) (fit : Fintype.card (Pins a E) < 2^d)
    (cs : List ↥A) (s bits : List Bool) (ok : AdmittedTape a f A d bits)
    (eq : bits = framed a f d (cs.map Subtype.val) ++ s) (acc : α) (n k : ℕ) :
    popPassing a f A step fit bits ok acc n k =
      ⟨cs.reverse.foldr step acc,s,n+streamSize (b+q) d cs.length,k+cs.length+1⟩ := by
  induction cs generalizing bits acc n k with
  | nil =>
    change bits = false::s at eq
    subst bits
    rw [popPassing]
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
    rw [popPassing]
    change popPassing a f A step fit h.rest good.2
      (step (asMember a f A fit h.value good.1) acc) (n+h.reads+1) (k+1) = _
    rw [head,count,ih h.rest good.2 rest]
    simp only [List.reverse_cons,List.foldr_append,List.foldr_cons,List.foldr_nil,
      List.length_cons,streamSize_succ]
    congr 1 <;> omega

theorem pop_reverse (step : ↥A → α → α) (fit : Fintype.card (Pins a E) < 2^d)
    (cs : List ↥A) (s bits : List Bool) (ok : AdmittedTape a f A d bits)
    (eq : bits = framed a f d (cs.reverse.map Subtype.val) ++ s) (acc : α) :
    popPassing a f A step fit bits ok acc 0 0 =
      ⟨cs.foldr step acc,s,streamSize (b+q) d cs.length,cs.length+1⟩ := by
  rw [popPassing_eq a f A step fit cs.reverse s bits ok eq]
  simp only [List.reverse_reverse,List.length_reverse,zero_add]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.popPassing_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.pop_reverse
