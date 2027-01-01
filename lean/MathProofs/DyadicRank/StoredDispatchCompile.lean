import MathProofs.DyadicRank.StoredDispatchTurn
import MathProofs.DyadicRank.StoredWordInspection
import MathProofs.DyadicRank.StoredHeadControl

/-! Compute both directions before descending. All four calls use one
pair of banks. Only the directory and the prepared lists persist as
read-only inputs. The inspection price uses the two computed spans. -/
noncomputable section
namespace DyadicRank.StoredDispatch
open Batch (bits)
open StoredJet (Site)
open StoredBuild (Lists Carry)
open StoredStream (clean inspection paths)
open StoredNet (Net plus)
open StoredHead (controls)
open Route (Input Tables route)
variable {n p b r q U D : ℕ} [Fact q.Prime] {x : Work} {N : Input n} {f : Source n}

def compile (D b q r : ℕ) [Fact q.Prime] (f : Source n) (B : Lists n) :
    (h : ℕ) → List (Fin n) → Tables n h → ℕ → Carry n (Site n p) → Work →
      Net (Site n p) Unit × Work × ℕ
  | 0, _, _, _, _, x => (StoredNet.scalar (.lit 0),x,0)
  | h+1, vs, T, k, C, x =>
    let a := turn D b q r f B T.lr T.rl (left vs) (right vs) k C x
    let c := turn D b q r f B T.rl T.lr (right vs) (left vs) k C a.2.1
    let l := compile D b q r f B h (left vs) T.ll a.1.next a.1.carry c.2.1
    let u := compile D b q r f B h (right vs) T.rr c.1.next c.1.carry l.2.1
    let g := (paths B T.lr T.rl vs.toFinset + paths B T.rl T.lr vs.toFinset) *
      (p*(a.1.span+c.1.span))
    (plus (plus (plus l.1 u.1) a.1.body) c.1.body,u.2.1,l.2.2+u.2.2+a.2.2+c.2.2+g)

def limit (D b q r U : ℕ) [Fact q.Prime] (N : Input n) (B : Lists n)
    (p h : ℕ) (vs : List (Fin n)) (k : ℕ) :=
  StoredPivot.fees q N h vs * cutRate n b r U +
    inspection q N B p h vs (route (clean N) h vs).1 k +
    controls (test n p D) h + 4*vs.length*bits n*h

set_option maxHeartbeats 2800000 in
theorem compile_spec (hq : q ≤ 2^b) (hf : Covers N q U f) (hr : 1 ≤ r)
    (B : Lists n) (h : ℕ) (vs : List (Fin n)) (k : ℕ) (C : Carry n (Site n p))
    (hn : vs.Nodup) (ha : bounded (Sparse.host N) r h vs)
    (hk : k+(h+1)*n+1 ≤ D) (hx : Ready n b r x) :
    let z := compile D b q r f B h vs (route (clean N) h vs).1 k C x
    z.1 = StoredNet.compile q b N B h vs k C ∧ Kept n b r x z.2.1 ∧
      z.2.2 ≤ limit D b q r U N B p h vs k := by
  induction h generalizing vs k C x with
  | zero => exact ⟨rfl,Kept.refl _ _ _ _,Nat.zero_le _⟩
  | succ h ih =>
    obtain ⟨hs,ht,_⟩ := shores hn
    obtain ⟨ha,hc,hl,hu⟩ := Sparse.split_bounds ha
    have he : (left vs).length+(right vs).length = vs.length := by
      rw [← List.length_append,DyadicRank.join]
    have hm : (left vs).length+(right vs).length ≤ n := by
      rw [he,← List.toFinset_card_of_nodup hn]
      exact (Finset.card_le_univ _).trans (Fintype.card_fin n).le
    obtain ⟨ea,wa,ka,fa⟩ := turn_spec hq hf hr B _ _ hs ht hm ha C hk hx
    obtain ⟨ec,wc,kc,fc⟩ := turn_spec hq hf hr B _ _ ht hs ((Nat.add_comm _ _).trans_le hm)
      hc C hk (hx.next wa)
    obtain ⟨el,wl,fl⟩ := ih _ _ _ hs hl ka (hx.next (wa.trans wc))
    obtain ⟨eu,wu,fu⟩ := ih _ _ _ ht hu kc (hx.next (wa.trans (wc.trans wl)))
    simp only [route,compile]
    refine ⟨?_,wa.trans (wc.trans (wl.trans wu)),?_⟩
    · rw [el,eu,ea,ec]
      rfl
    · refine (Nat.add_le_add_right
        (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add fl fu) fa) fc) _).trans_eq ?_
      rw [ea,ec]
      simp only [limit,StoredPivot.fees,inspection,route,controls,side,
        StoredBuild.factors,List.length_map]
      rw [← he]
      ring

end DyadicRank.StoredDispatch
