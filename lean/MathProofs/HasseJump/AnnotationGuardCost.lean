import MathProofs.HasseJump.AnnotationGuard
import MathProofs.HasseJump.AnnotationCompareTime

/-! # Uniform cost of support and capacity tests on arbitrary lists -/

namespace HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire
open HasseTreedepth Param

variable {M : CostModel}

theorem pts_hasPair : PTS M fun z : ℕ × Mask × ℕ × ℕ =>
    hasPair z.1 z.2.1 z.2.2.1 z.2.2.2 := by
  have r : PTS M fun x : (ℕ × Mask × ℕ × ℕ) × ℕ × ℕ => x.1 := PTS.fst
  have i := time_colour.use r.fst' r.snd'.snd'.fst' PTS.snd.fst'
  have j := time_colour.use r.fst' r.snd'.snd'.snd' PTS.snd.snd'
  exact pts_anyB PTS.snd.fst' (i.and' j)

theorem pts_collision : PTS M fun x : ℕ × Ports ℕ × Ports ℕ =>
    collision x.1 x.2 := by
  have z : PTS M fun x : ℕ × Ports ℕ × Ports ℕ => x.2 := PTS.snd
  have col := time_colour.use PTS.fst z.fst'.fst' z.snd'.fst'
  have incoming := z.fst'.snd'.fst'.and' z.snd'.snd'.fst'
  have outgoing := z.fst'.snd'.snd'.and' z.snd'.snd'.snd'
  exact col.and' (incoming.or' outgoing)

-- Reuse the ordinary product code through all four marking levels.
scoped instance baseDataCode {K : Type} [Code K] : Code (BaseData K) := by
  infer_instance

scoped instance storeDataCode {K : Type} [Code K] : Code (StoreData K) := by
  infer_instance

theorem pts_roomTest : PTS M fun z : ℕ × StoreData (Ports ℕ) =>
    roomTest z.1 z.2 := by
  have r : PTS M fun x : (ℕ × StoreData (Ports ℕ)) × Ports ℕ × Ports ℕ =>
      collision x.1.1 x.2 := (PTS.fst.fst'.pair PTS.snd).comp pts_collision
  exact (pts_anyB PTS.snd.fst'.snd'.fst' r).not'

theorem pts_slotTest (out : Bool) : PTS M fun z : ℕ × ℕ × StoreData (Ports ℕ) =>
    slotTest z.1 out z.2.1 z.2.2 := by
  have r : PTS M fun x : (ℕ × ℕ × StoreData (Ports ℕ)) × Ports ℕ => x.1 := PTS.fst
  have bit : PTS M (slot (K := ℕ) out) := by
    cases out
    · exact PTS.snd.fst'
    · exact PTS.snd.snd'
  have colourOK := time_colour.use r.fst' PTS.snd.fst' r.snd'.fst'
  exact pts_anyB PTS.snd.snd'.fst'.fst' (colourOK.and' (PTS.snd.comp bit))

theorem pts_backedTest :
    PTS M fun z : ℕ × Mask × StoreData (Ports ℕ) × StoreData (Ports ℕ) =>
      backedTest z.1 z.2.1 z.2.2.1 z.2.2.2 := by
  have r : PTS M fun x :
      (ℕ × Mask × StoreData (Ports ℕ) × StoreData (Ports ℕ)) × ℕ × ℕ => x.1 := PTS.fst
  have a := (r.fst'.pair (PTS.snd.fst'.pair r.snd'.snd'.fst')).comp (pts_slotTest true)
  have b := (r.fst'.pair (PTS.snd.snd'.pair r.snd'.snd'.snd')).comp (pts_slotTest false)
  exact pts_allB PTS.snd.fst' (a.and' b)

theorem pts_guardTest :
    PTS M fun z : ℕ × Mask × Mask × StoreData (Ports ℕ) × StoreData (Ports ℕ) =>
      guardTest z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 := by
  have r : PTS M fun z : ℕ × Mask × Mask × StoreData (Ports ℕ) × StoreData (Ports ℕ) =>
      z.2 := PTS.snd
  have st := r.snd'.snd'
  have ts := st.snd'.pair st.fst'
  exact ((PTS.fst.pair (r.fst'.pair st)).comp pts_backedTest).and'
    ((PTS.fst.pair (r.snd'.fst'.pair ts)).comp pts_backedTest)

end HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire
