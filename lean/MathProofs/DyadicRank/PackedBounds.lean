import MathProofs.DyadicRank.PackedStore
import MathProofs.DyadicRank.PackedSweep
import MathProofs.DyadicRank.TemplateTraffic

/-! Express both the instruction count and the extra traffic without
summing over jobs. At positive arity the two counts have different
walk bounds. In particular there are at most floor(W/p) headers. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Packed
open Template Tape.Ram
open Route (Input)
variable {n p : ℕ}

def lengthAt (code : List (Block p)) (e u : ℕ) := code.length*e+slope code*u

theorem lengthAt_eq (N : Input n) (p : ℕ) :
    lengthAt (program p) (eligible N p).card (imageCount N p) = steps N p := by
  have h := discover_spec N p
  have he := h.instructions
  have hu := contents_eq h
  rw [contents_length] at hu
  simp only [instructions,imageTotal,List.length_map,List.map_map,Function.comp_def,
    turn,reversePush_size,h.count,hu] at he
  exact he

theorem lengthAt_mono (code : List (Block p)) {e f u v : ℕ} (he : e ≤ f) (hu : u ≤ v) :
    lengthAt code e u ≤ lengthAt code f v :=
  Nat.add_le_add (Nat.mul_le_mul_left _ he) (Nat.mul_le_mul_left _ hu)

theorem passCost_le (n : ℕ) (code : List (Block p)) (e u : ℕ) :
    passCost n code e u ≤ headWidth n + e*headRate n +
      (2+reverseRate n (dataWidth n))*lengthAt code e u := by
  let r := reverseRate n (dataWidth n)
  obtain ⟨ha,hb⟩ := loops_le code
  have he := Nat.mul_le_mul_right e ha
  have hu := Nat.mul_le_mul_right u hb
  have hl : dataWidth n+1 ≤ r := by unfold r reverseRate; omega
  have hs : loops code*(u*r+e*(dataWidth n+1)) ≤ r*lengthAt code e u := by
    calc
      _ ≤ loops code*(u*r+e*r) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left e hl) _)
      _ = r*(loops code*e+loops code*u) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.add_le_add he hu)
  change _ ≤ _ + (2+r)*lengthAt code e u
  rw [Nat.add_mul 2 r,passCost]
  unfold lengthAt at hs ⊢
  dsimp only [r] at hs ⊢
  omega

/-- A maximum-sized job can use only the images of one bucket.
The second term gives zero in the empty case. -/
def depthAt (n : ℕ) (code : List (Block p)) (e u : ℕ) :=
  min (code.length+slope code*n+1) (lengthAt code e u+e)

theorem depthAt_le (N : Input n) (p : ℕ) :
    programDepth N p ≤ depthAt n (program p) (eligible N p).card (imageCount N p) := by
  rw [depthAt,lengthAt_eq]
  refine le_min ?_ (programDepth_steps N p)
  have h := discover_spec N p
  rw [← h.depth,room_iff]
  intro f hf
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hf
  have hd := (h.data j hj).1
  have hl : j.2.length ≤ n := by
    rw [← List.toFinset_card_of_nodup hd]
    simpa only [Fintype.card_fin] using Finset.card_le_univ j.2.toFinset
  change (build p j).size < _
  rw [build_size]
  exact Nat.lt_succ_of_le (Nat.add_le_add_left (Nat.mul_le_mul_left _ hl) _)

def runAt (n p b e u : ℕ) :=
  let a := regWidth n p
  let L := stackWidth n p
  let code := program p
  b+2+(lengthAt code e u*deliveredRate b a L+e*(boundary b a L+1)+1) +
    passCost n code e u

theorem runAt_eq (b : ℕ) (N : Input n) (p : ℕ) :
    runAt n p b (eligible N p).card (imageCount N p) = runCost b N p := by
  simp only [runAt,lengthAt_eq,runCost,programBody]

theorem runAt_mono (n p b : ℕ) {e f u v : ℕ} (he : e ≤ f) (hu : u ≤ v) :
    runAt n p b e u ≤ runAt n p b f v := by
  have hl := lengthAt_mono (program p) he hu
  have hr := Nat.add_le_add (Nat.mul_le_mul_right
    (deliveredRate b (regWidth n p) (stackWidth n p)) hl)
    (Nat.mul_le_mul_right (boundary b (regWidth n p) (stackWidth n p)+1) he)
  exact Nat.add_le_add (Nat.add_le_add_left (Nat.succ_le_succ hr) _)
    (passCost_mono n (program p) he hu)

end DyadicRank.Sieve.Pinned.Discovery.Packed
