import MathProofs.DyadicRank.StoredPhysicalSource

/-! A prime request passes the generator its current workspace. The
opening pays for generating the program once and for saving it with
numbered registers. All site queries share this execution. -/
noncomputable section
namespace DyadicRank.StoredIssue
open Radix
open StoredJet (Site Program)
open StoredPhysical (Valid changing changing_good overhead query save)
open StoredTraffic (Image)
open Sieve.Pinned (Rows entry)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {n p b M l L G : ℕ} {W : Type} {N : Route.Input n} {u : Bank}

abbrev Generator (n p : ℕ) (W : Type) := PrimeTape.Entry → W → Program n p × W × ℕ

def Issues (ok : W → Prop) (N : Route.Input n) (b L G : ℕ) (F : Generator n p W) : Prop :=
  ∀ q : PrimeTape.Entry, q.val ≤ 2^b → (16 : ZMod q.val) ≠ 0 → ∀ x, ok x →
    let z := F q x
    Valid N L q.val z.1 ∧ ok z.2.1 ∧ z.2.2 ≤ G

def feed (b M L : ℕ) (F : Generator n p W) (l : ℕ) (u : Bank) :
    Joint.Feed (Site n p) (W × Bank × Bank × Bank) :=
  fun q v =>
    let z := F q v.1
    let a := changing b M L (fun _ => z.1) l u q v.2
    ⟨a.point,a.opening+z.2.2,(z.2.1,a.work)⟩

def ready (ok : W → Prop) (n p b L : ℕ) (v : W × Bank × Bank × Bank) :=
  ok v.1 ∧ StoredSource.ready n p b L v.2

theorem feed_good {ok : W → Prop} {F : Generator n p W} (w : Rows n p)
    (hw : ∀ i, Sieve.small M (w i)) (hi : Image l M w u)
    (hf : Issues ok N b L G F) (q : PrimeTape.Entry) (hq : q.val ≤ 2^b)
    (ho : (16 : ZMod q.val) ≠ 0) :
    Joint.Good (ready ok n p b L) (feed b M L F l u) (fun i => entry N w i.1 i.2)
      (overhead l n M p b L (save n p L+G)) (query l n M p b L) q := by
  intro v hv
  obtain ⟨hp,hx,hg⟩ := hf q hq ho v.1 hv.1
  obtain ⟨hd,ht,he⟩ := changing_good (N := N) (L := L) (P := fun _ => (F q v.1).1)
    w hw hi q hq hp v.2 hv.2
  refine ⟨⟨hx,hd⟩,(Nat.add_le_add ht hg).trans_eq ?_,he⟩
  exact Nat.add_assoc _ _ _

end DyadicRank.StoredIssue
