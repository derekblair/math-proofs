import URMForestReplay

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest
open Finset
variable {v m d : ℕ}

/-- Interpret the two masks and all endpoint words, including the
ports of deleted occurrences. The reference tree supplies only proofs. -/
def readMask {n : ℕ} (a : Bus n) := univ.filter (fun i => a i = true)

theorem readMask_eq {n : ℕ} (s : Finset (Fin n)) : readMask (maskBits s) = s := by
  ext i
  simp [readMask,maskBits]

def readEnds (z : Frame v m d) (fit : ∀ q, number d (z.ends q) < v) :
    Fin m → Fin v × Fin v :=
  let p := fun q => (⟨number d (z.ends q),fit q⟩ : Fin v)
  fun i => (p (i,false),p (i,true))

theorem endWords_num (hv : v < 2^d) (t : SmallTree v m) (q : Port m) :
    number d ((frameOf d t).ends q) = (endpoint t.ends q).val :=
  number_digits _ _ ((endpoint t.ends q).isLt.trans hv)

theorem frame_fit (hv : v < 2^d) (t : SmallTree v m) (z : Frame v m d)
    (eq : z = frameOf d t) (q : Port m) : number d (z.ends q) < v := by
  rw [eq,endWords_num hv]
  exact (endpoint t.ends q).isLt

theorem readEnds_eq (hv : v < 2^d) (t : SmallTree v m) (z : Frame v m d)
    (eq : z = frameOf d t) : readEnds z (frame_fit hv t z eq) = t.ends := by
  subst z
  funext i
  exact Prod.ext (Fin.ext (endWords_num hv t (i,false))) (Fin.ext (endWords_num hv t (i,true)))

def rebuild (t : SmallTree v m) (W : Finset (Fin v)) (H : Finset (Fin m))
    (p : Fin m → Fin v × Fin v) (a : W = t.vertices) (b : H = t.edges) (c : p = t.ends) :
    SmallTree v m where
  vertices := W
  edges := H
  ends := p
  inside := by rw [a,b,c]; exact t.inside
  bridge := by rw [b,c]; exact t.bridge

theorem rebuild_eq (t : SmallTree v m) (W : Finset (Fin v)) (H : Finset (Fin m))
    (p : Fin m → Fin v × Fin v) (a : W = t.vertices) (b : H = t.edges) (c : p = t.ends) :
    rebuild t W H p a b c = t := by
  subst W
  subst H
  subst p
  rfl

def readFrame (hv : v < 2^d) (t : SmallTree v m) (z : Frame v m d) (eq : z = frameOf d t) :=
  rebuild t (readMask z.vertices) (readMask z.edges) (readEnds z (frame_fit hv t z eq))
    (by rw [eq]; exact readMask_eq t.vertices)
    (by rw [eq]; exact readMask_eq t.edges)
    (readEnds_eq hv t z eq)

theorem readFrame_eq (hv : v < 2^d) (t : SmallTree v m) (z : Frame v m d)
    (eq : z = frameOf d t) : readFrame hv t z eq = t := by
  unfold readFrame
  apply rebuild_eq

def replayPrice (v m d : ℕ) := v*editPrice v m d

/-- Keep the reference choice of successive deletions. Only the log
is used as input to the update circuit. Its generation is unpriced. -/
def applyLog (hv : v < 2^d) (g : SmallTree v m) (l : Steps v m) (t : SmallTree v m)
    (ok : (replaySteps v l (frameOf d g)).value = frameOf d t) : Output (SmallTree v m) :=
  let z := replaySteps v l (frameOf d g)
  ⟨readFrame hv t z.value ok,z.gates⟩

theorem applyLog_eq (hv : v < 2^d) (g : SmallTree v m) (l : Steps v m) (t : SmallTree v m)
    (ok : (replaySteps v l (frameOf d g)).value = frameOf d t) :
    applyLog hv g l t ok = ⟨t,replayPrice v m d⟩ := by
  simp only [applyLog,readFrame_eq,replaySteps_gates,replayPrice]

def reduceFrame (hv : v < 2^d) (hm : m < 2^d) (w : Fin m → Weight) (T : Finset (Fin v))
    (g : SmallTree v m) (hb : T ⊆ g.vertices) :=
  let c := compress w T g hb
  applyLog hv g c.log c.tree (replaySteps_trace hv hm c.trace)

theorem reduceFrame_eq (hv : v < 2^d) (hm : m < 2^d) (w : Fin m → Weight) (T : Finset (Fin v))
    (g : SmallTree v m) (hb : T ⊆ g.vertices) :
    reduceFrame hv hm w T g hb = ⟨(compress w T g hb).tree,replayPrice v m d⟩ := by
  simp only [reduceFrame,applyLog_eq]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.readMask_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.endWords_num
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.frame_fit
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.readEnds_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.rebuild_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.readFrame_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.applyLog_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.reduceFrame_eq
