import URMFeedLoad

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.Feed.Peak
open Stream.Returns (Head getBit putBit)
open Sequential.Serial.Ribbon.Spindle (cells)

/-- Both sides of both heads, including every popped bit. -/
def tagCells (s : Scan) := cells s.source+cells s.kept

def pause : ℕ → Scan → Scan
  | 0, s => s
  | i+1, s =>
    match step s with
    | none => s
    | some (_,u) => pause i u

theorem tag_growth {s v : Scan} {p : ℕ} (h : step s = some (p,v)) :
    tagCells s ≤ tagCells v := by
  obtain ⟨pc,⟨xs,f⟩,d⟩ := s
  cases pc with
  | done => cases h
  | read =>
    cases xs <;> simp only [step,getBit] at h <;> cases h <;>
      simp only [tagCells,cells,List.length_cons] <;> omega
  | save | test =>
    simp only [step] at h
    cases h
    simp only [tagCells,cells,putBit,List.length_cons,List.length_tail] <;> omega

theorem tag_peak {s v : Scan} {j p : ℕ} (tr : Path s j p v)
    (halt : step v = none) (i : ℕ) : tagCells (pause i s) ≤ tagCells v := by
  revert i
  revert halt
  induction tr with
  | nil =>
    intro halt i
    cases i <;> simp only [pause,halt,le_refl]
  | cons go _ ih =>
    intro halt i
    cases i with
    | zero => exact (tag_growth go).trans (ih halt 0)
    | succ i => simp only [pause,go]; exact ih halt i

theorem peel_peak (s d : Head) (p i : ℕ) :
    tagCells (pause i ⟨.read,s,d⟩) ≤ tagCells (peel s d p).1 := by
  obtain ⟨_,_,path,_,stop⟩ := peel_path s d p
  exact tag_peak path stop i

/-- A cut on either tag of the same run. The first save head
continues directly into the second tag, with no intermediate copy. -/
def tagCut (x : Head) (second : Bool) (i : ℕ) :=
  let a := peel x blank 0
  if second then tagCells (pause i ⟨.read,a.1.source,a.1.kept⟩)
  else tagCells (pause i ⟨.read,x,blank⟩)

theorem tagCut_le (x : Head) (second : Bool) (i : ℕ) :
    tagCut x second i ≤ tagCells (header x).1 := by
  let a := peel x blank 0
  cases second with
  | true => exact peel_peak a.1.source a.1.kept a.2 i
  | false =>
    exact (peel_peak x blank 0 i).trans (peel_peak a.1.source a.1.kept a.2 0)

theorem tagged (n m : ℕ) (xs f : List Bool) (second : Bool) (i : ℕ) :
    let p := headBits n m
    let x : Head := ⟨p ++ xs,f⟩
    tagCut x second i ≤ cells x+p.length := by
  intro p x
  refine (tagCut_le x second i).trans ?_
  simp only [x,p,header_eq,tagCells,cells,List.length_append,List.length_reverse,List.length_nil]
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.Feed.Peak
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.Feed.Peak.tag_growth
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.Feed.Peak.tag_peak
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.Feed.Peak.peel_peak
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.Feed.Peak.tagCut_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.Feed.Peak.tagged
