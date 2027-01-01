import MathProofs.HasseJump.ParentSearch
import MathProofs.HasseJump.RealizationCost
import MathProofs.HasseJump.CertificateCost

/-! # Polynomial verification of a width witness on coded graphs
Read the leading n by n square, with absent bits interpreted as false. -/
namespace HasseJump.Frontier
open HasseTreedepth Param

abbrev Matrix := List (List Bool)
abbrev Instance := ℕ × ℕ × Matrix × Matrix

def impliesB (a b : Bool) := !a || b

private theorem imp_eq (a b : Bool) : impliesB a b ↔ (a → b) := by
  cases a <;> simp [impliesB]

def keep (n : ℕ) (g r : Matrix) (x y : ℕ) :=
  entry r x y && (decide (x = y) || (List.range n).any fun z =>
    entry r z x && (entry g z y || entry g y z))

def checkWidth (q : Instance) :=
  let l := List.range q.1
  let g := entry q.2.2.1
  let r := entry q.2.2.2
  (l.all fun x => r x x) &&
  ((l.all fun x => l.all fun y => l.all fun z =>
    impliesB (r x y) (impliesB (r y z) (r x z))) &&
  ((l.all fun x => l.all fun y => impliesB (r x y) (impliesB (r y x) (decide (x = y)))) &&
  ((l.all fun x => l.all fun y => l.all fun z =>
    impliesB (r x y) (impliesB (r x z) (r y z || r z y))) &&
  ((l.all fun x => l.all fun y => impliesB (g x y) (r x y || r y x)) &&
  (l.all fun x => decide ((l.filter (keep q.1 q.2.2.1 q.2.2.2 x)).length ≤ q.2.1 + 1))))))

def readRel (n : ℕ) (r : Matrix) (x y : Fin n) := entry r x y
def graph (n : ℕ) (g : Matrix) (x y : Fin n) : Prop := entry g x y
instance (n : ℕ) (g : Matrix) : DecidableRel (graph n g) := by
  unfold graph; infer_instance

private theorem range_eq (n : ℕ) : List.range n = (List.finRange n).map Fin.val := by
  apply List.ext_getElem <;> simp

theorem keep_length (n : ℕ) (g r : Matrix) (x : Fin n) :
    ((List.range n).filter (keep n g r x)).length =
      (bag (graph n g) (readRel n r) x).card := by
  rw [range_eq,List.filter_map,List.length_map,
    ← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
  congr 1
  ext y
  simp [-List.map_coe_finRange_eq_range,mem,keep,range_eq,graph,readRel,Fin.ext_iff]

theorem checkWidth_iff (n t : ℕ) (g r : Matrix) :
    checkWidth (n,t,g,r) ↔ Valid (graph n g) (readRel n r) t := by
  have all (f : ℕ → Bool) : (List.range n).all f ↔ ∀ x : Fin n, f x := by
    simp [-List.map_coe_finRange_eq_range,range_eq]
  simp only [checkWidth,Bool.and_eq_true,all,imp_eq,Bool.or_eq_true,decide_eq_true_eq,
    keep_length,Valid,readRel,graph,Fin.ext_iff]

variable {M : CostModel} {A : Type} [Code A]

private theorem pts_imp {f g : A → Bool} (hf : PTS M f) (hg : PTS M g) :
    PTS M fun a => impliesB (f a) (g a) := hf.not'.or' hg

theorem pts_keep {n x y : A → ℕ} {g r : A → Matrix}
    (hn : PTS M n) (hg : PTS M g) (hr : PTS M r) (hx : PTS M x) (hy : PTS M y) :
    PTS M fun a => keep (n a) (g a) (r a) (x a) (y a) :=
  (pts_entry hr hx hy).and' ((PTS.eq' hx hy).or' (pts_anyB (PTS.range' hn)
    ((pts_entry (pts_up hr) PTS.snd (pts_up hx)).and'
      ((pts_entry (pts_up hg) PTS.snd (pts_up hy)).or'
        (pts_entry (pts_up hg) (pts_up hy) PTS.snd)))))

theorem pts_checkWidth : PTS M checkWidth := by
  have l : PTS M fun q : Instance => List.range q.1 := PTS.range' PTS.fst
  have r : PTS M fun q : Instance => q.2.2.2 := PTS.snd.snd'.snd'
  have g : PTS M fun q : Instance => q.2.2.1 := PTS.snd.snd'.fst'
  have xy := pts_entry (pts_up (β := ℕ) (pts_up (β := ℕ) r)) PTS.fst.snd' PTS.snd
  have yx := pts_entry (pts_up (β := ℕ) (pts_up (β := ℕ) r)) PTS.snd PTS.fst.snd'
  have r3 := pts_up (β := ℕ) (pts_up (β := ℕ) (pts_up (β := ℕ) r))
  have xz := pts_entry r3 PTS.fst.fst'.snd' PTS.snd
  have yz := pts_entry r3 PTS.fst.snd' PTS.snd
  have zy := pts_entry r3 PTS.snd PTS.fst.snd'
  have b : PTS M fun q : Instance × ℕ => (List.range q.1.1).filter (keep q.1.1 q.1.2.2.1 q.1.2.2.2 q.2) :=
    PTS.filter₂ (pts_up l) (pts_keep PTS.fst.fst'.fst' (pts_up (pts_up g)) (pts_up (pts_up r)) PTS.fst.snd' PTS.snd)
  exact (pts_allB l (pts_entry (pts_up r) PTS.snd PTS.snd)).and'
    ((pts_allB l (pts_allB (pts_up l) (pts_allB (pts_up (pts_up l))
      (pts_imp (pts_up xy) (pts_imp yz xz))))).and'
    ((pts_allB l (pts_allB (pts_up l) (pts_imp xy (pts_imp yx (PTS.eq' PTS.fst.snd' PTS.snd))))).and'
    ((pts_allB l (pts_allB (pts_up l) (pts_allB (pts_up (pts_up l))
      (pts_imp (pts_up xy) (pts_imp xz (yz.or' zy)))))).and'
    ((pts_allB l (pts_allB (pts_up l) (pts_imp
      (pts_entry (pts_up (pts_up g)) PTS.fst.snd' PTS.snd) (xy.or' yx)))).and'
    (pts_allB l (PTS.le' (PTS.length' b)
      (PTS.fst.snd'.fst'.add (PTS.const 1))))))))

def writeRel {n : ℕ} (r : Fin n → Fin n → Bool) : Matrix :=
  (List.finRange n).map fun x => (List.finRange n).map (r x)

theorem read_write {n : ℕ} (r : Fin n → Fin n → Bool) :
    readRel n (writeRel r) = r := by
  funext x y
  simp [readRel,entry,writeRel,List.getD,x.isLt,y.isLt]

theorem exists_checkWidth (n t : ℕ) (g : Matrix) :
    (∃ r, checkWidth (n,t,g,r)) ↔ TreewidthLE (graph n g) t := by
  constructor
  · rintro ⟨r,h⟩
    obtain ⟨D,_⟩ := sound _ _ _ ((checkWidth_iff _ _ _ _).mp h)
    exact ⟨D⟩
  · rintro ⟨D⟩
    obtain ⟨r,h⟩ := complete _ _ D
    exact ⟨writeRel r,(checkWidth_iff _ _ _ _).mpr (by rw [read_write]; exact h)⟩


open Refinement Certificate

def pointerStep (p : List ℕ) (x y : ℕ) :=
  decide (x = y) || decide (p.getD x 0 = y + 1)

def expandPointers (n : ℕ) (p : List ℕ) : Matrix :=
  (List.range n).map fun x => (List.range n).map fun y =>
    (flood (pointerStep p) (List.range n) y).any fun z => decide (z = x)

theorem expandPointers_encode {n : ℕ} (p : Fin n → Option (Fin n)) :
    expandPointers n (encode p) = writeRel (closure (List.finRange n) p) := by
  have step (a b : Fin n) : pointerStep (encode p) a b =
      decide (a = b ∨ p a = some b) := by
    have rd : (encode p).getD a 0 = ptr p a := by
      rw [encode,getD_of_lt _ (by simp)]
      simp
    unfold pointerStep
    rw [rd]
    cases h : p a <;> simp [ptr,h,Fin.ext_iff]
  have m (y : Fin n) : flood (pointerStep (encode p)) (List.range n) y.val =
      (flood (fun a b => decide (a = b ∨ p a = some b)) (List.finRange n) y).map Fin.val := by
    rw [range_eq,flood,flood,List.foldl_map,show [y.val] = [y].map Fin.val from rfl]
    apply List.foldl_hom (List.map Fin.val)
    intro w _
    simp only [grow,List.filter_map,List.any_map,Function.comp_def,step]
  unfold expandPointers writeRel
  rw [range_eq,List.map_map]
  apply List.map_congr_left
  intro x _
  simp only [Function.comp_apply,List.map_map]
  apply List.map_congr_left
  intro y _
  apply Bool.eq_iff_iff.mpr
  simp [Function.comp_def,m,closure,Fin.val_inj]

abbrev PointerInput := ℕ × ℕ × Matrix × List ℕ

def checkParentsWidth (q : PointerInput) :=
  checkWidth (q.1,q.2.1,q.2.2.1,expandPointers q.1 q.2.2.2)

theorem checkParentsWidth_iff (n t : ℕ) (g : Matrix) (p : Fin n → Option (Fin n)) :
    checkParentsWidth (n,t,g,encode p) ↔
      Valid (graph n g) (closure (List.finRange n) p) t := by
  rw [checkParentsWidth,checkWidth_iff,expandPointers_encode,read_write]

theorem pts_expandPointers {n : A → ℕ} {p : A → List ℕ} (hn : PTS M n) (hp : PTS M p) :
    PTS M fun a => expandPointers (n a) (p a) := by
  have l := PTS.range' hn
  have step : PTS M fun q : Args ((A × ℕ) × ℕ) =>
      pointerStep (p q.1.1.1) q.2.1 q.2.2 :=
    (PTS.eq' PTS.snd.fst' PTS.snd.snd').or'
      (PTS.eq' (PTS.getD' (PTS.fst.fst'.fst'.comp hp) PTS.snd.fst' 0)
        (PTS.snd.snd'.add (PTS.const 1)))
  have f := pts_flood (p := fun q : (A × ℕ) × ℕ => pointerStep (p q.1.1))
    step (pts_up (pts_up l)) PTS.snd
  exact PTS.map₂ l (PTS.map₂ (pts_up l) (pts_anyB f (PTS.eq' PTS.snd PTS.fst.fst'.snd')))

theorem pts_checkParentsWidth : PTS M checkParentsWidth :=
  (PTS.fst.pair (PTS.snd.fst'.pair (PTS.snd.snd'.fst'.pair
    (pts_expandPointers PTS.fst PTS.snd.snd'.snd')))).comp pts_checkWidth

theorem exists_checkParentsWidth (n t : ℕ) (g : Matrix) :
    (∃ p, checkParentsWidth (n,t,g,p)) ↔ TreewidthLE (graph n g) t := by
  constructor
  · rintro ⟨p,h⟩
    exact (exists_checkWidth n t g).mp ⟨expandPointers n p,h⟩
  · intro h
    have hs := (parentSearch_none (graph n g) t (List.finRange n) List.mem_finRange).not.mpr
      (not_not.mpr h)
    obtain ⟨r,hr⟩ := Option.ne_none_iff_exists'.mp hs
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hr)
    exact ⟨encode p,(checkParentsWidth_iff n t g p).mpr (parentSearch_some _ _ hr)⟩

end HasseJump.Frontier
