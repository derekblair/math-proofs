import MathProofs.HasseJump.BagLeafTraceHeaders

/-! # Generating the sparse transition dictionary on the tree machine -/

namespace HasseJump.Frontier.Detour.Leaf.Port.Discovery.Numbered.Program.Local
open HasseTreedepth Param Interior Slack

abbrev Spec := (ℕ × ℕ) × (Mask × List ℕ) × ℕ × Form
abbrev Components := List Spec × List Branch

variable {n : ℕ} {H : List (Head n)} {h : Head n}

def spec (c : Config n) (H : List (Head n)) (h : Head n) : Spec :=
  ((c.price (mask h),c.cap-(mask h).card),(names (mask h),(amounts c h).sort (· ≤ ·)),
    tag H (some h),form H h)

def components (c : Config n) (H : List (Head n)) : Components :=
  (H.map (spec c H),(alternatives H).map (branch H))

def compatible (p : Spec) (i : ℕ) (x y : Branch) :=
  sameForm p.2.2.2 (produce p.1.1 p.1.2 p.2.1.1 i x y)

def lines (p : Spec) (i : ℕ) (x : Branch) (L : List Branch) :=
  (L.filter (compatible p i x)).map fun y => (p.2.2.1,i,x.1.2,y.1.2)

def build (q : Components) :=
  q.1.flatMap fun p => p.2.1.2.flatMap fun i => q.2.flatMap fun x => lines p i x q.2

theorem compatible_eq (c : Config n) (m : h ∈ H) (i : ℕ) (x y : Option (Head n)) :
    compatible (spec c H h) i (branch H x) (branch H y) =
      decide (send c.price c.cap (mask h) i x y = h) := by
  apply Bool.eq_iff_iff.mpr
  simp only [compatible,spec,sameForm_iff,produce_eq,decide_eq_true_eq]
  exact (form_iff m (send_face _ _ _ _ _).symm).trans eq_comm

theorem lines_eq (c : Config n) (m : h ∈ H) (i : ℕ) (x : Option (Head n)) :
    lines (spec c H h) i (branch H x) ((alternatives H).map (branch H)) =
      ((alternatives H).filter fun y => decide (send c.price c.cap (mask h) i x y = h)).map
        (entry H h i x) := by
  rw [lines,List.filter_map,List.map_map]
  simp only [Function.comp_def,compatible_eq c m]
  rfl

theorem build_eq (c : Config n) (H : List (Head n)) :
    build (components c H) = dictionary c H := by
  simp only [build,components,List.flatMap_map,dictionary]
  apply List.flatMap_congr
  intro h m
  apply List.flatMap_congr
  intro i _
  apply List.flatMap_congr
  intro x _
  exact lines_eq c m i x

set_option synthInstance.maxSize 1024

variable {M : CostModel} {X : Type} [Code X] {p : X → Spec} {j : X → ℕ}
  {u v : X → Branch} {L : X → List Branch}

theorem pts_compatible (a : PTS M p) (i : PTS M j) (x : PTS M u) (y : PTS M v) :
    PTS M fun z => compatible (p z) (j z) (u z) (v z) :=
  pts_sameForm a.snd'.snd'.snd' (pts_produce a.fst'.fst' a.fst'.snd' a.snd'.fst'.fst' i x y)

theorem pts_lines (a : PTS M p) (i : PTS M j) (x : PTS M u) (l : PTS M L) :
    PTS M fun z => lines (p z) (j z) (u z) (L z) := by
  have keep := PTS.filter₂ (P := fun z => compatible (p z) (j z) (u z)) l
    (pts_compatible (pts_up a) (pts_up i) (pts_up x) PTS.snd)
  exact PTS.map₂ (F := fun z (y : Branch) => ((p z).2.2.1,j z,(u z).1.2,y.1.2)) keep
    ((pts_up a.snd'.snd'.fst').pair ((pts_up i).pair
      ((pts_up x.fst'.snd').pair PTS.snd.fst'.snd')))

theorem pts_build : PTS M build := by
  have inner : PTS M fun z : (Components × Spec) × ℕ =>
      z.1.1.2.flatMap fun x => lines z.1.2 z.2 x z.1.1.2 :=
    PTS.flatMap₂ (F := fun (z : (Components × Spec) × ℕ) x => lines z.1.2 z.2 x z.1.1.2)
      PTS.fst.fst'.snd' (pts_lines PTS.fst.fst'.snd' PTS.fst.snd' PTS.snd PTS.fst.fst'.fst'.snd')
  have outer : PTS M fun z : Components × Spec =>
      z.2.2.1.2.flatMap fun i => z.1.2.flatMap fun x => lines z.2 i x z.1.2 :=
    PTS.flatMap₂ (F := fun (z : Components × Spec) i =>
      z.1.2.flatMap fun x => lines z.2 i x z.1.2) PTS.snd.snd'.fst'.snd' inner
  exact PTS.flatMap₂ (F := fun (q : Components) (p : Spec) =>
    p.2.1.2.flatMap fun i => q.2.flatMap fun x => lines p i x q.2) PTS.fst outer

end HasseJump.Frontier.Detour.Leaf.Port.Discovery.Numbered.Program.Local
