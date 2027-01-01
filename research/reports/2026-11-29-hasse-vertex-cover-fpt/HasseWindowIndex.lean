import HassePacketLookup
import HassePacketTandem

/-! Index a fixed submission even when the strict reader cannot
use its guides. Only a successful check of the entire submission
releases a lookup function. A fallback query starts at the saved
entry of the window and never needs an expanded list of words. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness
open HasseVertexCoverFPT Replay.Batch
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

abbrev WindowIndex := Active × (ℕ → Option PairedShot)

private def atCut (s : Active) : Option PairedShot :=
  s.pc.map fun l => expose pairedCode l s.stacks

private def fromCut (s : Active) (depth len j : ℕ) : Option PairedShot :=
  if j < len then atCut (travel pairedCode pairedMatch depth j s) else none

variable {I : Input} {s v : Active} {xs : List Packet}

private theorem atCut_step (h : Aligned I s) (lt : s.acc.steps < (pairedLog I).length) :
    ∃ l w, atCut s = some (expose pairedCode l w) ∧
      ((pairedLog I).drop s.acc.steps).head? = some (expose pairedCode l w).edge := by
  obtain ⟨pc,w,a⟩ := s
  cases pc with
  | none => exact (lt.ne (h.halt_iff.mp rfl)).elim
  | some l =>
    obtain ⟨_,step⟩ := h.expose
    refine ⟨l,w,rfl,?_⟩
    change ((pairedLog I).drop a.steps).head? = _
    rewrite [step]; rfl

private theorem fromCut_step (h : Aligned I s) (depth len j : ℕ)
    (fits : s.acc.steps + len ≤ (pairedLog I).length) (lt : j < len) :
    ∃ x, fromCut s depth len j = some x ∧ CompiledAt I (s.acc.steps+j) x ∧
      (allCodes I)[s.acc.steps+j]? = some x.code := by
  obtain ⟨valid,time⟩ := h.travel pairedMatch depth j
  obtain ⟨l,w,hit,edge⟩ := atCut_step valid (by rw [time]; omega)
  rw [h.after_travel pairedMatch depth j,List.head?_drop] at edge
  refine ⟨_,?_,at_exposed I _ l w edge,?_⟩
  · rw [fromCut,ite_eq_left lt,hit]
  · rw [allCodes,codes,List.getElem?_map,edge,Option.map_some,(expose_step pairedCode l w).2.2]

namespace Tandem

/-- Reuse all band inputs on strict success. If a guide fails,
validate with the retrying reader before allowing even a lookup at
offset zero. On that path a query may need a fresh local seek. -/
def indexWindow (p : Tandem I) (xs : List Packet) (depth : ℕ) : Option WindowIndex :=
  match indexPackets pairedCode pairedMatch p.lead.state xs with
  | some (u,vs) => some (u,findShot pairedCode vs)
  | none => (p.receive xs).map fun u => (u,fromCut p.lead.state depth (u.acc.steps-p.time))

private theorem strict_state (p : Tandem I) {vs : List (TileView Bus (Label pairedBody.Lbl))}
    (pass : indexPackets pairedCode pairedMatch p.lead.state xs = some (v,vs)) :
    xs.foldl (acceptPacket pairedCode pairedMatch) (some p.lead.state) = some v := by
  rewrite [← indexPackets_eq,pass]; rfl

theorem indexWindow_state (p : Tandem I) (xs : List Packet) (depth : ℕ) :
    (p.indexWindow xs depth).map Prod.fst = p.receive xs := by
  rw [indexWindow]
  cases a : indexPackets pairedCode pairedMatch p.lead.state xs with
  | none => cases p.receive xs <;> rfl
  | some r =>
    obtain ⟨u,vs⟩ := r
    exact (strict_retry (strict_state p a)).symm

/-- A reusable index of the complete accepted interval. This includes
zero-length windows, a final transition into halt and clipped spans. -/
theorem indexWindow_ok (p : Tandem I) (depth : ℕ) (pass : p.receive xs = some v) :
    let len := (xs.flatMap Packet.words).length
    ∃ get, p.indexWindow xs depth = some (v,get) ∧
      (∀ j, get j = none ↔ len ≤ j) ∧
      ∀ j < len, ∃ x, get j = some x ∧ CompiledAt I (p.time+j) x ∧
        (xs.flatMap Packet.words)[j]? = some x.code := by
  dsimp only
  rw [indexWindow]
  cases a : indexPackets pairedCode pairedMatch p.lead.state xs with
  | some r =>
    obtain ⟨u,vs⟩ := r
    have ok := strict_state p a
    have same : u = v := Option.some.inj ((strict_retry ok).symm.trans pass)
    subst u
    have reader : lookupPackets pairedCode pairedMatch p.lead.state xs =
        findShot pairedCode vs := by rw [lookupPackets,a]
    refine ⟨findShot pairedCode vs,rfl,?_,?_⟩
    · rw [← reader]
      exact packet_miss p.lead.valid ok
    · rw [← reader]
      exact packet_lookup p.lead.valid ok
  | none =>
    obtain ⟨valid,words⟩ := p.lead.valid.retry_sound (xs := xs) (eq := pairedMatch) pass
    have size := congrArg List.length words
    simp only [unread,List.length_map,List.length_drop,List.length_append] at size
    have left := p.lead.valid.le
    have right := valid.le
    have len : v.acc.steps-p.time = (xs.flatMap Packet.words).length := by
      unfold time
      omega
    have fits : p.lead.state.acc.steps + (xs.flatMap Packet.words).length ≤
        (pairedLog I).length := by omega
    simp only [pass,Option.map_some,len]
    refine ⟨fromCut p.lead.state depth (xs.flatMap Packet.words).length,rfl,?_,?_⟩
    · intro j
      constructor
      · intro miss
        by_contra! lt
        obtain ⟨_,hit,_⟩ := fromCut_step p.lead.valid depth _ j fits lt
        rw [hit] at miss
        contradiction
      · intro le
        rw [fromCut,ite_eq_right (not_lt.mpr le)]
    · intro j lt
      obtain ⟨x,hit,step,word⟩ := fromCut_step p.lead.valid depth _ j fits lt
      refine ⟨x,hit,step,?_⟩
      simp only [unread,List.map_drop] at words
      change (allCodes I).drop p.lead.state.acc.steps =
        xs.flatMap Packet.words ++ (allCodes I).drop v.acc.steps at words
      rw [← List.getElem?_drop,words,List.getElem?_append_left lt] at word
      exact word

end Tandem
end HasseCounting.Stack.SampleSweep.Segment.Witness
