import HasseGuidedOffer
import HasseTileReplay

/-! Verify an arbitrary stream of tagged tiles. Failure is absorbing.
Every accepted prefix identifies a sequence of full compiled edges,
including their order, even if no halt is required. -/
namespace HasseCounting.Stack.Replay.Batch
variable {K L : Type} [DecidableEq K] {P : Program K L} {eq : MatchPC L}

abbrev Packet := Guide × Tile

def Packet.words (x : Packet) := x.2.expand

def acceptPacket (P : Program K L) (eq : MatchPC L) :
    ReaderState K L → Packet → ReaderState K L
  | some ⟨some l,v,a⟩, (g,t) =>
    (readTile P eq l v t g).map fun r => deposit a (r.1,r.2,t)
  | _, _ => none

theorem offer_accept (P : Program K L) (eq : MatchPC L) (depth : ℕ) (l : L)
    (v : File K) (a : Tally) :
    let y := offer P eq depth l v
    acceptPacket P eq (some ⟨some l,v,a⟩) (y.1,y.2.2.2) = some (deposit a y.2) := by
  dsimp only
  rw [acceptPacket,offer_read,Option.map_some]

private theorem packet_step {x : Packet} {s : ReaderState K L} {u : State K L Tally}
    (ok : acceptPacket P eq s x = some u) :
    x.2.Solid ∧ ∃ p, s = some p ∧
      Follows P p.pc (memory p.stacks 0) u.pc (memory u.stacks 0) x.words ∧
      p.acc.visit x.2 = u.acc := by
  obtain ⟨g,t⟩ := x
  rcases s with _ | ⟨pc,v,a⟩
  · contradiction
  cases pc with
  | none => contradiction
  | some l =>
    rw [acceptPacket] at ok
    cases h : readTile P eq l v t g with
    | none => rw [h] at ok; contradiction
    | some r =>
      rw [h,Option.map_some] at ok
      cases ok
      exact ⟨(readTile_ok h).1,_,rfl,(readTile_ok h).2,rfl⟩

theorem packets_ok {xs : List Packet} {s : ReaderState K L} {u : State K L Tally}
    (ok : xs.foldl (acceptPacket P eq) s = some u) :
    (∀ x ∈ xs, x.2.Solid) ∧ ∃ p, s = some p ∧
      Follows P p.pc (memory p.stacks 0) u.pc (memory u.stacks 0) (xs.flatMap Packet.words) ∧
      (xs.map Prod.snd).foldl Tally.visit p.acc = u.acc := by
  induction xs generalizing s with
  | nil => exact ⟨by simp,u,ok,.nil,rfl⟩
  | cons x xs ih =>
    rw [List.foldl_cons] at ok
    obtain ⟨all,q,first,rest,last⟩ := ih ok
    obtain ⟨solid,p,start,path,acc⟩ := packet_step first
    refine ⟨?_,p,start,?_,?_⟩
    · intro y mem
      rcases List.mem_cons.mp mem with rfl | tail
      · exact solid
      · exact all _ tail
    · rw [List.flatMap_cons]
      exact path.append rest
    · rw [List.map_cons,List.foldl_cons,acc,last]

/-- A single check of the endpoints of each span suffices for the
closed forms used at every accepted packet, including external ones. -/
theorem Tile.Solid.formulas {bs : Row} {m : ℕ} (h : (Tile.mk bs (m+1)).Solid)
    (a : WordRuns) :
    a.visit ⟨bs,m+1⟩ = a.rows (bs.map Prod.snd) m ∧
    ∀ b ∈ bs, area b.1 m = (m+1)*(b.1.size 0 + b.1.size m)/2 := by
  have pos : bs.all (fun b => b.1.positive m) = true := h
  constructor
  · rw [WordRuns.visit]
    exact ite_eq_left pos
  · intro b mem
    have p := List.all_eq_true.mp pos b mem
    simp only [Span.positive,decide_eq_true_eq] at p
    rw [area,ite_eq_left ⟨p.1.le,p.2.le⟩]

end HasseCounting.Stack.Replay.Batch
