import MathProofs.DyadicRank.StoredNetScalar
import MathProofs.DyadicRank.StoredPadCall

/-! Leave register zero outside the net. The two final gates read
the scalar result without any assumption on initial scratch. -/
noncomputable section
namespace DyadicRank.StoredNet
open StoredJet (Site Program)
open Tape.Formula (File slot slot_ne)
open Tape.Ram (SimpleCode)
open StoredPad (copyOut)
variable {n p : ℕ} {K : Type} [CommRing K]

def program (a : Net (Site n p) Unit) : Program n p :=
  let i := slot (Site n p) a.cost 0
  let j := slot (Site n p) a.cost (1+a.pos ())
  ⟨a.cost,a.emit a.cost 1 Sum.inl (copyOut i j)⟩

theorem program_spec (a : Net (Site n p) Unit) (ha : a.Valid K) (v : Site n p → K) :
    StoredPad.Computes (program a) v (a.eval v ()) ∧
    SimpleCode (program a).code ∧ (program a).code.length = a.cost+2 ∧
    (program a).k+1 = a.cost+1 := by
  let i := slot (Site n p) a.cost 0
  let j := slot (Site n p) a.cost (1+a.pos ())
  let f : Site n p → File (Site n p) a.cost := Sum.inl
  have hf (l : Site n p) : Live 1 (f l) := True.intro
  have hs : 1+a.cost ≤ a.cost+1 := (Nat.add_comm _ _).le
  have ht : SimpleCode (copyOut i j) :=
    StoredBind.simple_cons i (.const 1) (Or.inr (Or.inl rfl))
      (SimpleCode.single i (.mul i j) True.intro)
  obtain ⟨hcode,hlen⟩ := (ha.2 f hf hs (Tape.Formula.initial a.cost v)).1 _ ht
  refine ⟨?_,hcode,hlen,rfl⟩
  intro x hx
  change File (Site n p) a.cost → K at x
  obtain ⟨y,hr,hk,he⟩ := (ha.2 f hf hs x).2
  have hv : x ∘ f = v := funext hx
  have hy : y j = a.eval v () := (he ()).trans (by rw [hv])
  have hu := ha.1 ()
  have hn : j ≠ i := (slot_ne _ (by omega : 0 < 1+a.pos ()) (by omega : 1+a.pos () ≤ a.cost)).symm
  change (∀ l, Tape.run (a.emit a.cost 1 f (copyOut i j)) x (.inl l) = v l) ∧
    Tape.run (a.emit a.cost 1 f (copyOut i j)) x i = _
  rw [hr]
  constructor
  · intro l
    simp only [copyOut,Tape.run,Function.update_of_ne (show Sum.inl l ≠ i by simp [i,slot])]
    exact (hk _ (hf l)).trans (hx l)
  · simp only [copyOut,Tape.run,Tape.eval,Function.update_self,Function.update_of_ne hn,
      Int.cast_one,one_mul,hy]

end DyadicRank.StoredNet
