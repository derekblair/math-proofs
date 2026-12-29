import MathProofs.HasseJump.PairProjectionReduction
import MathProofs.HasseJump.CountingEncodeRun

/-! # Ordinary extension queries with binary replies

Retain the tagged question locally. Only the compressed order and
its list of deleted owners go to the extension counter. The reply
word is used verbatim, even for repeated or empty questions.
-/

namespace HasseJump.PairProjection
open HasseTreedepth Param Finset
open AnchorOrder (Batch fours)
open CountingEncode (word)

abbrev Envelope := Batch.Tagged × Uniform

def send (q : Batch.Tagged) : Envelope := (q,compress q.2)

noncomputable def receive (e : Envelope) := (e.1,word (countStars e.2))

theorem round_trip (q : Batch.Tagged) : receive (send q) = Batch.bits q :=
  congrArg (fun v => (q,word v)) (count_compress q.2).symm

theorem mail (qs : List Batch.Tagged) :
    (qs.map send).map receive = qs.map Batch.bits := by
  rw [List.map_map,show receive ∘ send = Batch.bits from funext round_trip]

theorem pts_send {M : CostModel} : PTS M (List.map send) :=
  PTS.map' (PTS.ident.pair (PTS.snd.comp pts_compress))

theorem owner_set (l : List ℕ) : (owners (doubleList l)).toFinset = l.toFinset := by
  ext i
  rw [List.mem_toFinset,List.mem_toFinset,owners,List.mem_dedup,List.mem_map]
  constructor
  · rintro ⟨j,m,e⟩
    obtain ⟨x,hx,jx⟩ := List.mem_flatMap.mp m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at jx
    exact (show x = i by omega) ▸ hx
  · exact fun h => ⟨2*i,(mem_doubleList l i false).mpr h,by omega⟩

theorem owner_count (k : ℕ) : (owners (doubleList (List.range k))).length = k := by
  rw [← List.toFinset_card_of_nodup (show (owners (doubleList (List.range k))).Nodup from
    List.nodup_dedup _),owner_set,List.toFinset_card_of_nodup List.nodup_range,List.length_range]

/-- This equality uses the particular generator, which deletes both
copies of every anchor. An arbitrary valid deletion may remove just one. -/
theorem request_half {x : AnchorOrder.Batch} {q : Batch.Tagged} (m : q ∈ Batch.requests x) :
    2 * stars.param (send q).2 = fours.param q.2 := by
  rw [Batch.request_param m]
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
  exact congrArg (2 * ·) (owner_count x.2.2.1)

end HasseJump.PairProjection
