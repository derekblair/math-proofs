import MathProofs.DyadicRank.StoredBankStep
import MathProofs.DyadicRank.StoredWordPackets

/-! The recursive state has no transform argument. The field matrix
in the proof is an invariant of the current bit image. -/
noncomputable section
namespace DyadicRank.StoredBank
open StoredHit (Holds row)
open StoredPivot (Step sample order update)
open StoredWord (tests record)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
variable {I : Type} [LinearOrder I] [Fintype I] {n A b q c k : ℕ}
variable [Fact q.Prime] {m s : Bank}

structure Result (I : Type) (n : ℕ) where
  steps : List (Step I (Fin n) ℕ)
  mem : Bank
  buf : Bank
  fee : ℕ

def scan (A b q c k : ℕ) (r u : I → ℕ) :
    List (Fin n × Finset I) → Bank → Bank → Result I n
  | [], m, s => ⟨[],m,s,0⟩
  | e::es, m, s =>
    let z := probe A b q c k r e.2 m s
    match z.1 with
    | none =>
      let t := scan A b q c k r u es m z.2.2.1
      { t with fee := z.2.2.2+t.fee }
    | some i =>
      let a := pivot A b q c r u m z.2.1 i
      let t := scan A b q c k r u es a.2.1 z.2.2.1
      ⟨⟨i,e.1,a.1⟩::t.steps,t.mem,t.buf,z.2.2.2+a.2.2+t.fee⟩

set_option maxHeartbeats 1600000 in
theorem scan_spec (hq : q ≤ 2^b) (R : I → Finset (Fin n))
    (ha : 0 < A) (hm : c+Fintype.card I*(Fintype.card I*b) ≤ m.size)
    (hc : c+Fintype.card I*(Fintype.card I*b) < 2^A)
    (hk : k+Fintype.card I*A < 2^A) (hs : k+Fintype.card I*A ≤ s.size)
    (js : List (Fin n)) (P : Matrix I I (ZMod q)) (hp : Holds A b c P m) :
    let z := scan A b q c k (row b) (base b c) (js.map (StoredStream.packet R)) m s
    let w := StoredPivot.scan R js P
    let d := Fintype.card I
    z.steps = w.map record ∧ Window c (c+d*(d*b)) m z.mem ∧
      Window k (k+d*A) s z.buf ∧
      z.fee ≤ ((js.map (tests R)).sum + w.length*(d+2*d^2))*rate A b := by
  induction js generalizing P m s with
  | nil => exact ⟨rfl,Window.refl _ _ _,Window.refl _ _ _,Nat.zero_le _⟩
  | cons j js ih =>
    obtain ⟨he,hv,hs',hf⟩ := probe_spec hq R j hp ha hc hk hs
    simp only [List.map_cons,StoredStream.packet,scan,he,hv,StoredPivot.scan,
      List.sum_cons,order]
    cases e : (Finset.univ.sort (· ≤ ·)).find? (fun i => decide (sample R P j i ≠ 0)) with
    | none =>
      obtain ⟨hx,hm',hu,ht⟩ := ih hm (hs.trans_eq hs'.size.symm) P hp
      exact ⟨hx,hm',hs'.trans hu,(Nat.add_le_add hf ht).trans_eq (by ring)⟩
    | some i =>
      have hi : sample R P j i ≠ 0 := by simpa using List.find?_some e
      obtain ⟨hx,hy,hw,ht⟩ := pivot_spec hq hp hm hc (sample R P j) i hi
      obtain ⟨he',hm',hu,hf'⟩ := ih (hm.trans_eq hw.size.symm) (hs.trans_eq hs'.size.symm) _ hy
      simp only [hx,List.map_cons,List.length_cons]
      exact ⟨congrArg (List.cons _) he',hw.trans hm',hs'.trans hu,
        (Nat.add_le_add (Nat.add_le_add hf ht) hf').trans_eq (by ring)⟩

end DyadicRank.StoredBank
