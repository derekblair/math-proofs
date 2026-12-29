import MathProofs.HasseJump.BagIncidenceTrace
import MathProofs.HasseJump.BagIncidenceExample

/-! # Width, count and a local correctness criterion for the transcript -/

namespace HasseJump.Frontier.Exact.Incidence
open HasseTreedepth Param Completion Transfer.Traversal

def Allowed (n w : ℕ) (q : Request) :=
  2 ≤ q.1 ∧ q.1 ≤ w ∧ q.2.code.N = n+n*n ∧ q.2.code.height ≤ 2 ∧
    TreewidthLE (HasseAdj q.2.code.rel) (w+1)

theorem calls {P : Poset} {d : Oracle}
    (ok : Answers d P.code.N (treewidth (HasseAdj P.code.rel))) :
    let w := treewidth (HasseAdj P.code.rel)
    (transcript P d).length = (if w ≤ 1 then 0 else w-1+(missing P).length) ∧
      ∀ q ∈ transcript P d, Allowed P.code.N w q := by
  let w := treewidth (HasseAdj P.code.rel)
  change (transcript P d).length = (if w ≤ 1 then 0 else w-1+(missing P).length) ∧ _
  by_cases small : w ≤ 1
  · have low := (Atoms.enabled_iff P 1).mpr small
    rw [transcript,if_pos low,if_pos small]
    exact ⟨rfl,fun _ m => (List.not_mem_nil m).elim⟩
  have two : 2 ≤ w := Nat.lt_of_not_ge small
  have large := mt (Atoms.enabled_iff P 1).mp small
  rw [transcript,if_neg large,if_neg small,locate ok two]
  have sizeBound : w ≤ P.code.N := Atoms.width_size P
  have fits (J : Fin P.code.N → Fin P.code.N → Prop) (fit : TreewidthLE J (w+1))
      (k : ℕ) (lo : 2 ≤ k) (hi : k ≤ w) : Allowed P.code.N w (k,query J) :=
    ⟨lo,hi,size J,short J,(query_iff (k := w+1) J (by omega)).mpr fit⟩
  constructor
  · rw [record,List.length_append,List.length_map,List.length_map,List.length_range,
      min_eq_right sizeBound,trials_length]
  intro q m
  unfold record at m
  rcases List.mem_append.mp m with early | later
  · obtain ⟨i,mi,rfl⟩ := List.mem_map.mp early
    have bound : i < min P.code.N w - 1 := List.mem_range.mp mi
    have fit : TreewidthLE (Completion.base P) (w+1) := by
      obtain ⟨D⟩ := base_width P
      exact ⟨⟨D.Node,D.finite,D.height,D.forest,D.bag,fun j => Nat.le_succ_of_le (D.small j),
        D.home,D.occurs,D.above,D.connected,D.edge⟩⟩
    exact fits (Completion.base P) fit (i+2) (by omega) (by omega)
  obtain ⟨J,mJ,rfl⟩ := List.mem_map.mp later
  have reliable : Reliable (service d P.code.N w) w :=
    fun H fit => usable ok two two le_rfl H fit
  exact fits J (trials_fit reliable (base_width P) J mJ) w two le_rfl

/-- The decisions may be arbitrary away from the questions actually asked. -/
theorem local_spec (P : Poset) (d : Oracle)
    (ok : ∀ q ∈ transcript P d, d q.1 q.2 = decision q.1 q.2) :
    let w := treewidth (HasseAdj P.code.rel)
    let s := solve P d
    verdict P s = (true,true) ∧ s.2.2.1 = w ∧ s.2.2.2.length = 2*P.code.N+1 ∧
      (transcript P d).length = (if w ≤ 1 then 0 else w-1+(missing P).length) ∧
      ∀ q ∈ transcript P d, Allowed P.code.N w q := by
  obtain ⟨questions,report⟩ := same_report (P := P) (d := d) (d' := decision) ok
  rw [questions,report]
  obtain ⟨verdictEq,eq,len⟩ := example_report P
  exact ⟨verdictEq,eq,len,calls (P := P) (answers _ _)⟩

end HasseJump.Frontier.Exact.Incidence
