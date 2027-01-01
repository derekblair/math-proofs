import MathProofs.HasseJump.BagLeafTraceTests

/-! # Building the ordered compact list and returning a labelled derivation

The starting data are the separate component lists and the output
dictionary. There is no cell list, rule relation or test program among
the inputs. All costs are polynomial in the explicit input code size.
-/

namespace HasseJump.Frontier.Detour.Leaf.Port.Discovery.Numbered.Program.Local
open HasseTreedepth Param Interior

abbrev Pieces := (List Priced × List Mask) × (List Pin × List Pin) × List Label
abbrev Bundle := Input × Pieces

variable {n : ℕ}

def pieces (c : Config n) (s t : Target n) : Pieces :=
  (((masks c.localBag).map (priced c),(masks c.localBag).map names),
    ((slots s).map (pin s),(slots t).map (pin t)),(alphabet c).map (label c))

def bundle (c : Config n) (s t : Target n) : Bundle := (input c s t,pieces c s t)

def cross {A B : Type} (u : List A) (v : List B) := u.flatMap fun x => v.map fun y => (x,y)

def assemble (p : Pieces) : List Item :=
  cross (cross p.1.1 p.1.2) (cross (cross p.2.1.1 p.2.1.2) p.2.2)

def valid (d : Data) (v : Item) :=
  sub v.1.1.1 v.1.2 && (fits d.2.2.1.2 v &&
    agree v.2.2.2 (both v.1.1.1 d.2.2.1.1))

def generate (q : Bundle) := (assemble q.2).filter (valid q.1.1)

theorem assemble_eq (c : Config n) (s t : Target n) :
    assemble (pieces c s t) = (Edit.candidates c s t).map (item c s t) := by
  simp only [assemble,pieces,cross,Edit.candidates,List.flatMap_assoc,List.flatMap_map,
    List.map_flatMap,List.map_map,Function.comp_def,item,alphabet]

theorem valid_eq (c : Config n) (s t : Target n) (v : Cell n) :
    valid (data c) (item c s t v) = decide (v.bag ⊆ v.seen ∧
      v.bag.card + load v.fst + load v.snd ≤ c.cap ∧ mask v.out = v.bag ∩ c.outgoing) := by
  apply Bool.eq_iff_iff.mpr
  rw [valid,Bool.and_eq_true,Bool.and_eq_true,fits_iff,decide_eq_true_eq]
  exact and_congr ((lists_names v.bag).sub (lists_names v.seen))
    (and_congr Iff.rfl ((lists_names (mask v.out)).agree
      ((lists_names v.bag).both (lists_names c.outgoing))))

theorem generate_eq (c : Config n) (s t : Target n) :
    generate (bundle c s t) = (Edit.compact c s t).map (item c s t) := by
  change (assemble (pieces c s t)).filter (valid (data c)) = _
  rw [assemble_eq,List.filter_map,Edit.compact]
  simp only [Function.comp_def,valid_eq]

def query (q : Bundle × Item) :=
  render equal check default ((q.1.1,generate q.1),q.2)

theorem query_eq (c : Config n) (s t : Target n) (v : Cell n) :
    query (bundle c s t,item c s t v) =
      if v ∈ (scan c (Edit.compact c s t)).keys then
        (true,labelTape (item c s t) ((scan c (Edit.compact c s t)).read v))
      else (false,[]) := by
  unfold query
  rw [generate_eq]
  exact render_eq (correct c s t) default v

theorem query_tree (c : Config n) (s t : Target n) (v : Cell n) :
    unpack (query (bundle c s t,item c s t v)).2 =
      if v ∈ (scan c (Edit.compact c s t)).keys then
        some (renameTree (item c s t) ((scan c (Edit.compact c s t)).read v))
      else none := by
  rw [query_eq]
  split
  · exact unpack_eq _ _
  rfl

set_option synthInstance.maxSize 1024

variable {M : CostModel} {X : Type} [Code X]

theorem pts_cross {A B : Type} [Code A] [Code B] {u : X → List A} {v : X → List B}
    (a : PTS M u) (b : PTS M v) : PTS M fun q => cross (u q) (v q) :=
  PTS.flatMap₂ (F := fun q x => (v q).map fun y => (x,y)) a
    (PTS.map₂ (F := fun (q : X × A) (y : B) => (q.2,y)) (pts_up b) (PTS.fst.snd'.pair PTS.snd))

theorem pts_assemble : PTS M assemble :=
  pts_cross (pts_cross PTS.fst.fst' PTS.fst.snd')
    (pts_cross (pts_cross PTS.snd.fst'.fst' PTS.snd.fst'.snd') PTS.snd.snd')

theorem pts_valid {d : X → Data} {u : X → Item} (a : PTS M d) (b : PTS M u) :
    PTS M fun q => valid (d q) (u q) :=
  (pts_sub b.fst'.fst'.fst' b.fst'.snd').and'
    ((pts_fits a.snd'.snd'.fst'.snd' b).and'
      (pts_agree b.snd'.snd'.snd' (pts_both b.fst'.fst'.fst' a.snd'.snd'.fst'.fst')))

theorem pts_generate : PTS M generate :=
  PTS.filter₂ (P := fun (q : Bundle) v => valid q.1.1 v) (PTS.snd.comp pts_assemble)
    (pts_valid PTS.fst.fst'.fst' PTS.snd)

theorem pts_query : PTS M query :=
  ((PTS.fst.fst'.pair (PTS.fst.comp pts_generate)).pair PTS.snd).comp
    (pts_render pts_equal pts_check default)

theorem query_time (M : CostModel) : ∃ τ, M.Runs query τ ∧ PolyIn τ csize := (pts_query (M := M)).1

end HasseJump.Frontier.Detour.Leaf.Port.Discovery.Numbered.Program.Local
