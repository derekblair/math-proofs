import MathProofs.HasseJump.CountForkCost

/-! # Independent paired writes and absolute names

A block knows the length of the previous program, never its contents.
A row has two names even when its sum is empty. Later uses of the names
are in target order, writes in reverse target order.
-/

namespace HasseJump.CountProgram.Targets
open Builder Guarded HasseTreedepth Param
open Sheets (Row)
open Binary (Rows)

def namePair (base afterRows : ℕ) : Names :=
  (base + 2*afterRows + 2,base + 2*afterRows + 3)

def labelRows (base : ℕ) (t : Rows) : List Named :=
  (List.range t.length).map fun j =>
    (t.getD j (⟨[],[],[]⟩,[]),namePair base (t.length - (j+1)))

def twoWrites (before : ℕ) (l : RowLine) : Program :=
  [shift before l,shift (before+1) (mark [] [(0,before+2)])]

def writes (base : ℕ) (t : Rows) (f : Key → RowLine) : Program :=
  (labelRows base t).reverse.flatMap fun a => twoWrites (a.2.1-2) (f a.1)

private theorem label_cons (p : ℕ) (x : Key) (t : Rows) :
    labelRows p (x :: t) = (x,namePair p t.length) :: labelRows p t := by
  have cancel (a j : ℕ) : a+1-(j+1) = a-j := by omega
  unfold labelRows
  rw [List.length_cons,range_succ_cons]
  simp only [List.map_cons,List.getD_cons_zero,List.map_map,Function.comp_def,
    List.getD_cons_succ,cancel,Nat.sub_zero]

private theorem store_eq (p : Program) (l : RowLine) :
    p ++ twoWrites p.length l = storePair p l := by
  simp [twoWrites,storePair,List.append_assoc]

/-- Appending the independent block has exactly the same content and
name assignment as the recursive emitter, starting at any program. -/
theorem writes_eq (p : Program) (t : Rows) (f : Key → RowLine) (g : Row → RowLine)
    (nd : (unpackRows t).Nodup) (ok : ∀ x ∈ t, f x = g (decodeKey x)) :
    let z := emit p g (unpackRows t)
    p ++ writes p.length t f = z.1 ∧
    Aligned (labelRows p.length t) (unpackRows t) z.2 ∧
    z.1.length = p.length + 2*t.length := by
  induction t with
  | nil => simp [unpackRows,emit,writes,labelRows,Aligned]
  | cons x t ih =>
    change (decodeKey x :: unpackRows t).Nodup at nd
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    obtain ⟨first,rest⟩ := List.forall_mem_cons.mp ok
    obtain ⟨out,names,len⟩ := ih tail rest
    let z := emit p g (unpackRows t)
    change Aligned _ _ z.2 at names
    change z.1.length = _ at len
    change p ++ writes p.length (x :: t) f = storePair z.1 (g (decodeKey x)) ∧
      Aligned (labelRows p.length (x :: t)) (decodeKey x :: unpackRows t)
        (fun y => if y = decodeKey x then (z.1.length+2,z.1.length+3) else z.2 y) ∧
      (storePair z.1 (g (decodeKey x))).length = p.length + 2*(x :: t).length
    refine ⟨?_,?_,?_⟩
    · have step : writes p.length (x :: t) f =
          writes p.length t f ++ twoWrites z.1.length (g (decodeKey x)) := by
        simp only [writes,label_cons,List.reverse_cons,List.flatMap_append,List.flatMap_cons,
          List.flatMap_nil,List.append_nil,namePair,Nat.add_sub_cancel,first,len]
      rw [step,← List.append_assoc,out]
      exact store_eq _ _
    · unfold Aligned at names ⊢
      rw [label_cons,List.map_cons,List.map_cons,names]
      refine congrArg₂ List.cons ?_ (List.map_congr_left ?_)
      · simp only [decodeNamed,namePair,if_pos rfl,len]
      · intro y hy
        have ne : y ≠ decodeKey x := fun e => fresh (e ▸ hy)
        rw [if_neg ne]
    · simp only [storePair,List.length_append,List.length_cons,List.length_nil]
      omega

variable {M : CostModel} {A : Type} [Code A]

theorem pts_labelRows {m : A → ℕ} {t : A → Rows} (base : PTS M m) (rows : PTS M t) :
    PTS M fun x => labelRows (m x) (t x) := by
  have j : PTS M fun q : A × ℕ => q.2 := PTS.snd
  have n := PTS.length' rows
  have offset := (pts_up base).add
    ((PTS.const 2).mul ((pts_up n).sub (j.add (PTS.const 1))))
  exact PTS.map₂ (PTS.range' n) ((PTS.getD' (pts_up rows) j (⟨[],[],[]⟩,[])).pair
    ((offset.add (PTS.const 2)).pair (offset.add (PTS.const 3))))

private theorem pts_shift {m : A → ℕ} {l : A → RowLine} (p : PTS M m) (v : PTS M l) :
    PTS M fun x => shift (m x) (l x) := by
  have n : PTS M fun q : A × Factor => m q.1 + 1 := (pts_up p).add (PTS.const 1)
  exact PTS.map₂ v (PTS.snd.fst'.pair
    ((n.sub PTS.snd.snd'.fst').pair (n.sub PTS.snd.snd'.snd')))

private theorem pts_twoWrites {m : A → ℕ} {l : A → RowLine} (p : PTS M m) (v : PTS M l) :
    PTS M fun x => twoWrites (m x) (l x) := by
  have copy : PTS M fun x => mark [] [(0,m x+2)] :=
    pts_mark (PTS.const []) (PTS.cons' ((PTS.const 0).pair (p.add (PTS.const 2))) (PTS.const []))
  exact PTS.cons' (pts_shift p v)
    (PTS.cons' (pts_shift (p.add (PTS.const 1)) copy) (PTS.const []))

theorem pts_writes {m : A → ℕ} {t : A → Rows} (f : A → Key → RowLine)
    (p : PTS M m) (v : PTS M t) (line : PTS M fun q : A × Key => f q.1 q.2) :
    PTS M fun x => writes (m x) (t x) (f x) := by
  have body : PTS M fun q : A × Named => f q.1 q.2.1 :=
    (PTS.fst.pair PTS.snd.fst').comp line
  exact PTS.flatMap₂ (F := fun x (a : Named) => twoWrites (a.2.1-2) (f x a.1))
    (Frontier.pts_reverse (pts_labelRows p v))
    (pts_twoWrites (PTS.snd.snd'.fst'.sub (PTS.const 2)) body)

end HasseJump.CountProgram.Targets
