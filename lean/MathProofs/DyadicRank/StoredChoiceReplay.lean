import MathProofs.DyadicRank.StoredChoiceLoop

/-! Replay a root-to-leaf word on demand. A free digit remembers
the head row in order. Every other generated digit chooses an
in-range row and multiplies it on the left by the old head. -/
noncomputable section
namespace DyadicRank.StoredChoice
open StoredJet (Program Site)
open StoredChain (Inputs)
open Tape (Formula)
open Tape.Formula (combine)
variable {n p : ℕ}

/-- Only paths reached by the controller are used. -/
def replay : (j : ℕ) → Inputs (Fin n) (Site n p) j →
    (List (Fin n → Formula (Site n p)) → Program n p) → List ℕ → Program n p
  | 0, _, F, _ => F []
  | _+1, _, F, [] => F []
  | j+1, w, F, d::ds =>
    if h : d < j then replay j (combine w ⟨d,h⟩) F ds
    else replay j (fun i => w i.succ) (fun zs => F (w 0 :: zs)) ds

theorem build (G : List ℕ → Program n p) (r : Rates) (j : ℕ)
    (w : Inputs (Fin n) (Site n p) j) (F : List (Fin n → Formula (Site n p)) → Program n p)
    (xs : List ℕ) (hx : Fits p j xs)
    (h : ∀ ds : List ℕ, G (ds.reverse ++ xs) = replay j w F ds) :
    Serves G r j xs (StoredPad.build j w F) := by
  induction j generalizing xs F with
  | zero =>
    have he : G xs = F [] := h []
    rw [StoredPad.build,← he]
    unfold Serves
    rw [bill]
    exact ⟨_,.one hx rfl,.leaf _⟩
  | succ j ih =>
    rw [StoredPad.build]
    apply node r hx
    · apply ih (fun i => w i.succ) (fun zs => F (w 0 :: zs)) (j::xs) (hx.push le_rfl)
      intro ds
      simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,replay,
        dite_eq_right (Nat.lt_irrefl j)] using h (j::ds)
    · intro i
      apply ih (combine w i) F (i.val::xs) (hx.push i.isLt.le)
      intro ds
      simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,replay,
        dite_eq_left i.isLt] using h (i.val::ds)

def invoke (a : Fin n) (P : Program (n+n) p) (xs : List ℕ) : Program n p :=
  replay p (Sieve.Pinned.middleInputs n p)
    (fun zs => StoredPad.call (StoredCut.grow p 2) P (StoredPad.inputs a zs)) xs.reverse

theorem reduce (a : Fin n) (P : Program (n+n) p) (r : Rates) :
    Serves (invoke a P) r p [] (StoredPad.reduce a P) := by
  unfold StoredPad.reduce
  apply build
  · exact ⟨Nat.zero_add _,by simp⟩
  · intro ds
    simp only [invoke,List.append_nil,List.reverse_reverse]

end DyadicRank.StoredChoice
