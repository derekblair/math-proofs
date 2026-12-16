import MathProofs.PolyspacePoset.SignedRows

/-! Assemble one complete child record. The coefficient is
updated modulo the word limit before any further descent. -/
namespace PolyspacePoset.Store.Physical.Builder
open Machine Serial
open Volume Division

section
variable {s : Sample}

def Signed.descend (p : Signed s) (c : ℤ) (f g : List ℕ) : Source :=
  let e := vertexKey s
  pendingCall (signedTape (p.rest.map e.up.code).tail
    (((p.term.coeff : Word (precision s.n)) * (c : Word (precision s.n))))
    (p.term.sites.map (siteKey e)++f) (p.term.doors.map (doorKey e)++g)
    ((coreLabels s).map e.code) (flagTape s))

theorem Signed.descend_eq (p : Signed s) (b : TermData (Vertex s)) :
    p.descend b.coeff (b.sites.map (siteKey (vertexKey s))) (b.doors.map (doorKey (vertexKey s))) =
      pendingCall (Signed.tape (s := s) ⟨p.rest.tail,p.term.extend b⟩) := by
  simp only [descend,tape,TermData.extend,List.map_append,Int.cast_mul,List.map_tail]

end

variable {X : Type} {W : Scope X} {s : X → Sample} {p : ∀ i, Signed (s i)}
  {f g : X → List ℕ}

def IsFactor (c : ℤ) := c = 2 ∨ c = -2 ∨ c = -1

theorem SignedRows.descend (h : SignedRows W p) {c : ℤ}
    (k : IsFactor c) (a : Span W f) (b : Span W g) :
    PrintsAt W (fun i => (p i).descend c (f i) (g i)) := by
  have m := h.size.precision
  have u : Marked W (fun i => bits (c : Word (precision (s i).n))) := by
    rcases k with rfl|rfl|rfl
    · simpa only [Int.cast_ofNat,one_add_one_eq_two] using
        sum_marked (x := fun _ => 1) (y := fun _ => 1) m (one_marked m) (one_marked m)
    · simpa only [Int.cast_neg,Int.cast_ofNat,← neg_add,one_add_one_eq_two] using
        sum_marked (x := fun _ => -1) (y := fun _ => -1) m (neg_unit_marked m) (neg_unit_marked m)
    · simpa only [Int.cast_neg,Int.cast_one] using neg_unit_marked m
  have v := product_marked (x := fun i => (p i).term.coeff) (y := fun _ => c) m h.coeff u
  exact marked_call (h.rest.tail.keyList.cat ((marked_fields v).cat
    ((h.sites.append a).keyList.cat ((h.doors.append b).keyList.cat
      (h.core.keyList.cat (flag_print h.flags))))))

end PolyspacePoset.Store.Physical.Builder
