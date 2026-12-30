import MathProofs.HasseJump.SlotBlock
import MathProofs.HasseJump.CountWrites

/-! # Addressing a numerical extrema block

The head of a row code gives its degree. Its position gives both names
before any product has been generated. Emit the pairs in reverse order
and report the positive addresses in the original order.
-/
namespace HasseJump.Clique.Slots.Syntax.Compiler
open CountProgram CountProgram.Builder HasseTreedepth Param

def labelled (m : ℕ) (t : List (List ℕ)) :=
  Postorder.labelRows ([] : List ℕ) m t

private def paired (s : ℕ) (l : Line) : Plan :=
  [l.map (fun e => (s+1-e.1,s+1-e.2)), [(s+2,0)]]

def assemble (m : ℕ) (t : List (List ℕ)) (f : List ℕ → Line) : Block :=
  let a := labelled m t
  (a.reverse.flatMap fun x => paired (x.2.1-2) (f x.1),
   a.map fun x => (m + 2*t.length + 1 - x.2.1,x.1.getD 0 0))

private theorem labelled_cons (m : ℕ) (x : List ℕ) (t : List (List ℕ)) :
    labelled m (x :: t) = (x,Targets.namePair m t.length) :: labelled m t := by
  have cancel (a j : ℕ) : a+1-(j+1) = a-j := by omega
  unfold labelled Postorder.labelRows
  rw [List.length_cons,range_succ_cons]
  simp only [List.map_cons,List.getD_cons_zero,List.map_map,Function.comp_def,
    List.getD_cons_succ,cancel,Nat.sub_zero]

private theorem labelled_rows (X : Pins) (m : ℕ) (xs : List Row) (nd : xs.Nodup) :
    labelled m (xs.map (rowCode X)) = xs.map fun u => (rowCode X u,locate m xs u) := by
  induction xs with
  | nil => simp [labelled,Postorder.labelRows]
  | cons u us ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    rw [List.map_cons,labelled_cons,List.map_cons,ih tail]
    refine congrArg₂ List.cons ?_ (List.map_congr_left ?_)
    · simp only [locate,batch,ite_true,names,batch_length,blank,List.length_replicate,
        Targets.namePair,List.length_map]
    · intro v hv
      have ne : v ≠ u := fun e => fresh (e ▸ hv)
      simp only [locate,batch,ite_eq_right ne]

theorem labelled_eq (X : Pins) (n m : ℕ) :
    labelled m ((order X n).map (rowCode X)) =
      (order X n).map fun u => (rowCode X u,locate m (order X n) u) :=
  labelled_rows X m _ ((order_perm X n).nodup_iff.mpr (Finset.nodup_toList _))

private theorem paired_eq (p : Plan) (l : Line) :
    p ++ paired p.length l = save p l := by
  have neg : relative (write p l) [(0,p.length+2)] = [(p.length+2,0)] := by
    change [((write p l).length+1-0,(write p l).length+1-(p.length+2))] = _
    rw [write_length,Nat.sub_zero,show p.length+1+1-(p.length+2) = 0 by omega]
  calc
    _ = (p ++ [relative p l]) ++ [[(p.length+2,0)]] :=
      (List.append_assoc p [relative p l] [[(p.length+2,0)]]).symm
    _ = save p l := congrArg (fun t : Line => write p l ++ [t]) neg.symm

open scoped Classical in
private theorem append_assembly (X : Pins) (p : Plan) (xs : List Row)
    (f : List ℕ → Line) (g : Row → Line) (h : ∀ u ∈ xs, f (rowCode X u) = g u) :
    p ++ (assemble p.length (xs.map (rowCode X)) f).1 = (batch p g xs).1 := by
  induction xs with
  | nil => simp [assemble,labelled,Postorder.labelRows,batch]
  | cons u us ih =>
    obtain ⟨first,rest⟩ := List.forall_mem_cons.mp h
    have step : (assemble p.length ((u :: us).map (rowCode X)) f).1 =
        (assemble p.length (us.map (rowCode X)) f).1 ++
          paired (batch p g us).1.length (g u) := by
      simp only [assemble,List.map_cons,labelled_cons,List.reverse_cons,
        List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,
        Targets.namePair,Nat.add_sub_cancel,first,List.length_map,batch_length]
    rw [step,← List.append_assoc,ih rest]
    exact paired_eq _ _

private theorem assemble_at (X : Pins) (n : ℕ) (p : Plan) (f : List ℕ → Line) (g : Row → Line)
    (h : ∀ u ∈ order X n, f (rowCode X u) = g u) :
    assemble p.length ((order X n).map (rowCode X)) f = block p.length (order X n) g := by
  refine Prod.ext ?_ ?_
  · exact (List.append_right_inj p).mp
      ((append_assembly X p _ f g h).trans (append_block p _ g).symm)
  · have degree (u : Row) : (rowCode X u).getD 0 0 = u.2 := rfl
    rw [block_tags]
    simp only [assemble,labelled_eq,List.map_map,Function.comp_def,addr,batch_length,
      List.length_map,degree]

theorem assemble_eq (X : Pins) (n m : ℕ) (f : List ℕ → Line) (g : Row → Line)
    (h : ∀ u ∈ order X n, f (rowCode X u) = g u) :
    assemble m ((order X n).map (rowCode X)) f = block m (order X n) g := by
  have e := assemble_at X n (blank m) f g h
  rw [show (blank m).length = m by simp [blank]] at e
  exact e

variable {M : CostModel} {A : Type} [Code A]

theorem pts_labelled {m : A → ℕ} {t : A → List (List ℕ)} (p : PTS M m) (v : PTS M t) :
    PTS M fun x => labelled (m x) (t x) :=
  Postorder.pts_labelRows [] p v

private theorem pts_paired {s : A → ℕ} {l : A → Line} (p : PTS M s) (v : PTS M l) :
    PTS M fun x => paired (s x) (l x) := by
  have n : PTS M fun q : A × ℕ × ℕ => s q.1 + 1 := (pts_up p).add (PTS.const 1)
  have shifted := PTS.map₂ (F := fun x (e : ℕ × ℕ) => (s x+1-e.1,s x+1-e.2)) v
    ((n.sub PTS.snd.fst').pair (n.sub PTS.snd.snd'))
  have neg : PTS M fun x => [(s x+2,0)] :=
    PTS.cons' ((p.add (PTS.const 2)).pair (PTS.const 0)) (PTS.const [])
  exact PTS.cons' shifted (PTS.cons' neg (PTS.const []))

theorem pts_assemble {m : A → ℕ} {t : A → List (List ℕ)} (f : A → List ℕ → Line)
    (p : PTS M m) (v : PTS M t) (line : PTS M fun q : A × List ℕ => f q.1 q.2) :
    PTS M fun x => assemble (m x) (t x) (f x) := by
  have a := pts_labelled p v
  have body : PTS M fun q : A × Postorder.Named (List ℕ) => f q.1 q.2.1 :=
    (PTS.fst.pair PTS.snd.fst').comp line
  have writes := PTS.flatMap₂ (F := fun x (r : Postorder.Named (List ℕ)) =>
      paired (r.2.1-2) (f x r.1)) (Frontier.pts_reverse a)
    (pts_paired (PTS.snd.snd'.fst'.sub (PTS.const 2)) body)
  have top := (p.add ((PTS.const 2).mul (PTS.length' v))).add (PTS.const 1)
  exact writes.pair (PTS.map₂ (F := fun x (r : Postorder.Named (List ℕ)) =>
    (m x + 2*(t x).length + 1 - r.2.1,r.1.getD 0 0)) a
    (((pts_up top).sub PTS.snd.snd'.fst').pair (PTS.getD' PTS.snd.fst' (PTS.const 0) 0)))

end HasseJump.Clique.Slots.Syntax.Compiler
