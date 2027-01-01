import MathProofs.HasseJump.BagIncidenceTapeRows

/-! # One tick per output record

Visit the right subtree first and prepend each record. The final
list is in left-first postorder without a reversal or a return stack.
-/

namespace HasseJump.Frontier.Exact.Incidence.Coded.Writer
open HasseTreedepth Param Finset BagTree Completion
open Slices (names part tag)

abbrev Job := ℕ × List ℕ × List ℕ
abbrev State := List Job × Tape

def visit (P : Poset) (m : Saved) (j : Job) (rest : List Job) (out : Tape) : State :=
  let n := P.code.N
  let s := j.2.1
  let b := j.2.2
  let d := region P s b
  let e := boundary P d b
  let v := pivots P m d e
  let z := least v
  let a := clean n b
  if ((decide (0 < j.1) && decide (j.1 ≤ n+1)) && decide (0 < s.length)) &&
      decide (0 < v.length) then
    let right := (j.1-1,difference n s d,a)
    let left := (j.1-1,difference n d [z],extend n z e)
    (right :: left :: rest,(false,a) :: out)
  else (rest,(true,a) :: out)

def tick (P : Poset) (m : Saved) (s : State) : State :=
  if s.1.length = 0 then s else
    visit P m (s.1.getD 0 (0,[],[])) s.1.tail s.2

def start (P : Poset) : State := ([(P.code.N+1,List.range P.code.N,[])],[])

def writeTape (P : Poset) (m : Saved) : Tape :=
  ((tick P m)^[2*P.code.N+1] (start P)).2

variable (P : Poset) (m : Saved)

def job (k : ℕ) (S B : Finset (Fin P.code.N)) : Job := (k,names P S,names P B)

theorem tick_cons (j : Job) (rest : List Job) (out : Tape) :
    tick P m (j :: rest,out) = visit P m j rest out := by
  have nz : rest.length + 1 ≠ 0 := by omega
  simp only [tick,List.length_cons,nz,ite_false,List.getD_cons_zero,List.tail_cons]

private theorem once (s : State) : (tick P m)^[1] s = tick P m s := rfl

theorem walk (k : ℕ) (bound : k ≤ P.code.N+1)
    (S B : Finset (Fin P.code.N)) (rest : List Job) (out : Tape) :
    let w := write Fin.val (Completion.tree P (current P m) k S B)
    (tick P m)^[w.length] (job P k S B :: rest,out) = (rest,w ++ out) := by
  induction k generalizing S B rest out with
  | zero =>
    simp only [Completion.tree,write,List.length_singleton,once,tick_cons,job,
      visit,lt_self_iff_false,decide_false,Bool.false_and,Bool.false_eq_true,ite_false,clean_eq] <;> rfl
  | succ k ih =>
    have prev : k ≤ P.code.N+1 := Nat.le_of_succ_le bound
    by_cases ne : S.Nonempty
    · let D := part P B (tag P B (S.min' ne))
      let E := contacts P D B
      let V := choices P (current P m) D B
      have nonempty : 0 < (names P S).length := by
        rw [names,List.length_map,row_length]
        exact card_pos.mpr ne
      have reg : region P (names P S) (names P B) = names P D := region_eq P S B ne
      have touch : boundary P (names P D) (names P B) = names P E := boundary_eq P B D
      have next : pivots P m (names P D) (names P E) = names P V := pivots_eq P m B D
      by_cases yes : V.Nonempty
      · let z := V.min' yes
        let L := job P k (D.erase z) (insert z E)
        let R := job P k (S \ D) B
        let a := (false,names P B)
        have step : tick P m (job P (k+1) S B :: rest,out) = (R :: L :: rest,a :: out) := by
          have fuel : 0 < k+1 := Nat.succ_pos k
          have cap : k+1 ≤ P.code.N+1 := bound
          have pos : 0 < (names P V).length := by
            rw [names,List.length_map,row_length]
            exact card_pos.mpr yes
          simp only [tick_cons,job,visit,reg,touch,next,clean_eq,least_eq P V yes,
            Bool.and_eq_true,decide_eq_true_eq,fuel,cap,nonempty,pos,
            true_and,ite_true,Nat.add_sub_cancel,difference_eq,
            erase_eq,extend_eq,L,R,a,z]
        let l := write Fin.val (Completion.tree P (current P m) k (D.erase z) (insert z E))
        let r := write Fin.val (Completion.tree P (current P m) k (S \ D) B)
        have treeEq : write Fin.val (Completion.tree P (current P m) (k+1) S B) = l ++ r ++ [a] := by
          have pick : (choices P (current P m) (part P B (tag P B (S.min' ne))) B).Nonempty := yes
          simp only [Completion.tree,dif_pos ne,dif_pos pick,write] <;> rfl
        dsimp only
        rw [treeEq,List.length_append,List.length_append,List.length_singleton,
          Function.iterate_succ_apply,step,Function.iterate_add_apply]
        have right : (tick P m)^[r.length] (R :: L :: rest,a :: out) =
            (L :: rest,r ++ (a :: out)) := ih prev (S \ D) B (L :: rest) (a :: out)
        have left : (tick P m)^[l.length] (L :: rest,r ++ (a :: out)) =
            (rest,l ++ (r ++ (a :: out))) := ih prev (D.erase z) (insert z E) rest _
        rw [right,left,List.append_assoc,List.append_assoc,List.singleton_append]
      · have empty : ¬ 0 < (names P V).length := by
          rw [names,List.length_map,row_length,card_pos]
          exact yes
        have none : ¬ (choices P (current P m) (part P B (tag P B (S.min' ne))) B).Nonempty := yes
        simp only [Completion.tree,dif_pos ne,dif_neg none]
        simp only [write,List.length_singleton,once,tick_cons,job,visit,
          reg,touch,next,decide_eq_false empty,Bool.and_false,Bool.false_eq_true,ite_false,clean_eq] <;> rfl
    · have empty : ¬ 0 < (names P S).length := by
        rw [names,List.length_map,row_length,card_pos]
        exact ne
      simp only [Completion.tree,dif_neg ne]
      simp only [write,List.length_singleton,once,tick_cons,job,visit,
        decide_eq_false empty,Bool.and_false,Bool.false_and,Bool.false_eq_true,ite_false,clean_eq] <;> rfl

end HasseJump.Frontier.Exact.Incidence.Coded.Writer
