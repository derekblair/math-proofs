import MathProofs.DyadicRank.StoredMeterCompile

/-! The rank counters refer to the current prime. Their correctness
uses the intervening bank preservation results, since each direction
and each child sees the workspace returned by the preceding call. -/
noncomputable section
namespace DyadicRank.StoredMeter
open StoredJet (Site)
open StoredBuild (Lists Carry)
open StoredDispatch (Source Work Ready Covers turn_spec)
open StoredStream (clean)
open StoredPath (Cursor Reads)
open StoredFlat (panels)
open Route (Input route)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {n p A D b q r U : ℕ} [Fact q.Prime] {m : Bank} {c t : Cursor}
  {N : Input n} {x : Work} {f : Source n}

set_option maxHeartbeats 2800000 in
theorem counters (hq : q ≤ 2^b) (hf : Covers N q U f) (hr : 1 ≤ r)
    (B : Lists n) (h : ℕ) (vs : List (Fin n)) (k : ℕ) (C : Carry n (Site n p))
    (hn : vs.Nodup) (ha : bounded (Sparse.host N) r h vs)
    (hk : k+(h+1)*n+1 ≤ D) (hx : Ready n b r x)
    (ht : Reads A m c (panels n h (route (clean N) h vs).1) t) :
    let z := compile A m D b q r f B h vs c k C x
    z.binary = requests q N h vs ∧ z.filters = StoredBuild.visits q N B p h vs k := by
  induction h generalizing vs k C x c t with
  | zero => exact ⟨rfl,rfl⟩
  | succ h ih =>
    obtain ⟨hs,hu,_⟩ := shores hn
    obtain ⟨ha,hb,hl,hr'⟩ := Sparse.split_bounds ha
    have hm : (left vs).length+(right vs).length ≤ n := by
      rw [← List.length_append,DyadicRank.join,← List.toFinset_card_of_nodup hn]
      exact (Finset.card_le_univ _).trans (Fintype.card_fin n).le
    obtain ⟨ea,wa,ka,_⟩ := turn_spec hq hf hr B _ _ hs hu hm ha C hk hx
    obtain ⟨ev,wv,kv,_⟩ := turn_spec hq hf hr B _ _ hu hs ((Nat.add_comm _ _).trans_le hm)
      hb C hk (hx.next wa)
    rw [route,panels,Reads,Reads] at ht
    obtain ⟨ha',hv',ht⟩ := ht
    obtain ⟨u,htl,htr⟩ := StoredPath.split _ ht
    rw [ea] at ka
    rw [ev] at kv
    let a := StoredDispatch.side b q N B (left vs).toFinset (right vs).toFinset k C
    let v := StoredDispatch.side b q N B (right vs).toFinset (left vs).toFinset k C
    obtain ⟨_,wl,_⟩ := StoredDispatch.compile_spec hq hf hr B _ _ _ a.carry hs hl ka
      (hx.next (wa.trans wv))
    have pl := ih _ _ a.carry hs hl ka (hx.next (wa.trans wv)) htl
    have pr := ih _ _ v.carry hu hr' kv (hx.next (wa.trans (wv.trans wl))) htr
    simp only [compile,ha',hv',StoredPorts.turn_eq,compile_eq _ _ _ _ _ _ _ _ _ htl,ea,ev]
    simp only [a,v] at pl pr
    rw [pl.1,pl.2,pr.1,pr.2]
    simp only [requests,StoredBuild.visits,pairs,StoredDispatch.side,StoredBuild.factors,
      List.length_map,Nat.add_sub_cancel_left,List.toFinset_card_of_nodup hs,
      List.toFinset_card_of_nodup hu,and_self]

end DyadicRank.StoredMeter
