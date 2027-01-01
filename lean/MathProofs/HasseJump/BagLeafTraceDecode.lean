import MathProofs.HasseJump.BagLeafTracePipeline

/-! # Recovering the actual ordered tree from labelled postorder code -/

namespace HasseJump.Frontier.Detour.Leaf.Port.Discovery.Numbered.Program
open HasseTreedepth Param Interior

variable {X Y : Type}

def labelTape (f : X → Y) : Tree X → List (Y × ℕ)
  | .tip v => [(f v,0)]
  | .one v l => labelTape f l ++ [(f v,1)]
  | .two v l r => labelTape f l ++ labelTape f r ++ [(f v,2)]

def renameTree (f : X → Y) : Tree X → Tree Y
  | .tip v => .tip (f v)
  | .one v l => .one (f v) (renameTree f l)
  | .two v l r => .two (f v) (renameTree f l) (renameTree f r)

def push : Option (List (Tree X)) → X × ℕ → Option (List (Tree X))
  | some s, (x,0) => some (.tip x :: s)
  | some (l :: s), (x,1) => some (.one x l :: s)
  | some (r :: l :: s), (x,2) => some (.two x l r :: s)
  | _, _ => none

def unpack (t : List (X × ℕ)) :=
  match t.foldl push (some []) with
  | some [z] => some z
  | _ => none

theorem fold_labelTape (f : X → Y) (t : Tree X) (s : List (Tree Y)) :
    (labelTape f t).foldl push (some s) = some (renameTree f t :: s) := by
  induction t generalizing s with
  | tip => rfl
  | one _ _ ih => rw [labelTape,List.foldl_append,ih]; rfl
  | two _ _ _ il ir => rw [labelTape,List.foldl_append,List.foldl_append,il,ir]; rfl

theorem unpack_eq (f : X → Y) (t : Tree X) :
    unpack (labelTape f t) = some (renameTree f t) := by
  rw [unpack,fold_labelTape]

theorem rename_id (t : Tree X) : renameTree id t = t := by
  induction t <;> simp [renameTree, *]

def fill (d : Y) (L : List Y) (t : Trace.Tape) :=
  t.map fun p => (L.getD p.1 d,p.2)

variable {n j : ℕ} {L : List (Cell n)} {t : Tree (Cell n)} {v : Cell n} {c : Config n}

theorem at_index (f : Cell n → Y) (d : Y) (m : v ∈ L) :
    (L.map f).getD (L.idxOf v) d = f v := by
  have lt := List.idxOf_lt_length_iff.mpr m
  rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact lt),List.getElem_map,
    List.getElem_idxOf lt]

theorem fill_write (f : Cell n → Y) (d : Y) (b : Builds (system c L) j v t) :
    fill d (L.map f) (Trace.write (fun x => L.idxOf x) t) = labelTape f t := by
  unfold fill
  induction b with
  | old _ ih => exact ih
  | tip m _ => simp only [Trace.write,labelTape,List.map_cons,List.map_nil,at_index f d (List.mem_toFinset.mp m)]
  | one m _ _ ih =>
    simp only [Trace.write,labelTape,List.map_append,List.map_cons,List.map_nil,ih,
      at_index f d (List.mem_toFinset.mp m)]
  | two m _ _ _ il ir =>
    simp only [Trace.write,labelTape,List.map_append,List.map_cons,List.map_nil,il,ir,
      at_index f d (List.mem_toFinset.mp m)]

theorem decode_recover (v : Cell n) (c : Config n) (L : List (Cell n)) :
    unpack (fill blank L (Trace.recover (compile c L,L.idxOf v)).2) =
      if v ∈ (scan c L).keys then some ((scan c L).read v) else none := by
  rw [Trace.recover_eq]
  split
  · rename_i m
    have b : Builds (system c L) L.toFinset.card v ((scan c L).read v) := read_builds m
    have h := fill_write id blank b
    rw [List.map_id] at h
    exact (congrArg unpack h).trans ((unpack_eq _ _).trans (congrArg some (rename_id _)))
  rfl

end HasseJump.Frontier.Detour.Leaf.Port.Discovery.Numbered.Program
