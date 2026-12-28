import MathProofs.HasseJump.ExpressionCutBounds
import MathProofs.HasseJump.BagCell
import MathProofs.HasseJump.CountDistinct
import MathProofs.HasseJump.Transfer

/-! # Counting distinct external neighbourhoods on a numbered cut

Each neighbourhood is listed in increasing global vertex order. Keep
one occurrence of each ordered pair of lists. The machine may receive
arbitrary lists, but correctness uses the canonical list of the cut.
-/

namespace HasseJump.Clique.Search.Cuts.Numeric
open HasseTreedepth Param Finset
open Profiles (target)

def code {n : ℕ} (S : Finset (Fin n)) := (Frontier.Exact.row S).map Fin.val

theorem inside {n : ℕ} (S : Finset (Fin n)) (x : Fin n) :
    x.val ∈ code S ↔ x ∈ S := by
  rw [code]
  simp only [List.mem_map,Fin.val_inj,exists_eq_right]
  rw [← List.mem_toFinset,Frontier.Exact.row_set]

private theorem faithful {n : ℕ} : Function.Injective (@code n) := by
  intro A B e
  ext x
  rw [← inside A x,← inside B x,e]

private def arc (d : Bool) (p : Poset) (i j : ℕ) :=
  let g := coverRows p.code
  bif d then entry g i j else (entry g i j || entry g j i)

private theorem arc_iff (d : Bool) (p : Poset) (x y : Fin p.code.N) :
    arc d p x.val y.val = true ↔ target d p x y := by
  cases d <;> simp only [arc,target,Bool.cond_false,Bool.cond_true,
    Bool.or_eq_true,entry_coverRows,coversB_eq_true,und]

private def outside (n : ℕ) (s : List ℕ) (f : ℕ → Bool) :=
  (List.range n).filter fun j => !decide (j ∈ s) && f j

private theorem outside_eq {n : ℕ} (S : Finset (Fin n)) (f : ℕ → Bool)
    (R : Fin n → Prop) [DecidablePred R] (h : ∀ x : Fin n, f x.val = true ↔ R x) :
    outside n (code S) f = code ((univ \ S).filter R) := by
  change outside n (code S) f = (Frontier.Exact.row ((univ \ S).filter R)).map Fin.val
  rw [outside,← List.map_coe_finRange_eq_range,List.filter_map,Frontier.Exact.row,
    Frontier.listing]
  refine congrArg (List.map Fin.val) (List.filter_congr fun x _ => Bool.eq_iff_iff.mpr ?_)
  simp only [Function.comp_def,Bool.and_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,
    decide_eq_true_eq,inside,h,mem_filter,mem_sdiff,mem_univ,true_and]

private def profile (d : Bool) (p : Poset) (s : List ℕ) (i : ℕ) :=
  (outside p.code.N s (arc d p i),outside p.code.N s (fun j => arc d p j i))

private def encodePair {n : ℕ} (r : Finset (Fin n) × Finset (Fin n)) :=
  (code r.1,code r.2)

private theorem profile_eq (d : Bool) (p : Poset) (S : Finset (Fin p.code.N))
    (x : Fin p.code.N) :
    profile d p (code S) x.val = encodePair (row (target d p) S x) :=
  Prod.ext (outside_eq S (arc d p x.val) (target d p x) (arc_iff d p x))
    (outside_eq S (fun j => arc d p j x.val) (fun y => target d p y x)
      (fun y => arc_iff d p y x))

def count (d : Bool) (p : Poset) (s : List ℕ) : ℕ :=
  (s.map (profile d p s)).dedup.length

theorem count_eq (d : Bool) (p : Poset) (S : Finset (Fin p.code.N)) :
    count d p (code S) = load (target d p) S := by
  let xs := (code S).map (profile d p (code S))
  have eq : xs.dedup.toFinset = (S.image (row (target d p) S)).image encodePair := by
    ext a
    rw [List.mem_toFinset,List.mem_dedup,mem_image]
    constructor
    · intro m
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp m
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
      rw [← List.mem_toFinset,Frontier.Exact.row_set] at hx
      exact ⟨_,mem_image_of_mem _ hx,(profile_eq d p S x).symm⟩
    · rintro ⟨r,m,rfl⟩
      obtain ⟨x,hx,rfl⟩ := mem_image.mp m
      exact List.mem_map.mpr ⟨x.val,(inside S x).mpr hx,profile_eq d p S x⟩
  have inj : Function.Injective (@encodePair p.code.N) := by
    intro a b h
    exact Prod.ext (faithful (congrArg Prod.fst h)) (faithful (congrArg Prod.snd h))
  change xs.dedup.length = (S.image (row (target d p) S)).card
  rw [← List.toFinset_card_of_nodup (List.nodup_dedup xs),eq,card_image_of_injective _ inj]

variable {M : CostModel}

private theorem pts_arc {A : Type} [Code A] {P : A → Poset} {I J : A → ℕ}
    (d : Bool) (p : PTS M P) (i : PTS M I) (j : PTS M J) :
    PTS M fun a => arc d (P a) (I a) (J a) := by
  have g := (p.comp pts_posetCode).comp pts_coverRows
  exact PTS.cond' (PTS.const d) (pts_entry g i j) ((pts_entry g i j).or' (pts_entry g j i))

private abbrev Point := (Poset × List ℕ) × ℕ

private theorem pts_profile (d : Bool) :
    PTS M fun q : Point => profile d q.1.1 q.1.2 q.2 := by
  have p : PTS M fun q : Point => q.1.1 := PTS.fst.fst'
  have s : PTS M fun q : Point => q.1.2 := PTS.fst.snd'
  have xs := PTS.range' ((p.comp pts_posetCode).comp pts_N)
  have out : PTS M fun z : Point × ℕ => !decide (z.2 ∈ z.1.1.2) :=
    (Frontier.Transfer.pts_member (pts_up s) PTS.snd).not'
  exact (PTS.filter₂ (P := fun (q : Point) j => !decide (j ∈ q.1.2) && arc d q.1.1 q.2 j)
    xs (out.and' (pts_arc d (pts_up p) PTS.fst.snd' PTS.snd))).pair
    (PTS.filter₂ (P := fun (q : Point) j => !decide (j ∈ q.1.2) && arc d q.1.1 j q.2)
      xs (out.and' (pts_arc d (pts_up p) PTS.snd PTS.fst.snd')))

private abbrev Pair := List ℕ × List ℕ

private theorem pts_distinct : PTS M fun xs : List Pair => xs.dedup := by
  let cmp := fun x y : Pair => eqN x.1 y.1 && eqN x.2 y.2
  have test : PTS M fun q : Pair × Pair => cmp q.1 q.2 :=
    (pts_eqN PTS.fst.fst' PTS.snd.fst').and' (pts_eqN PTS.fst.snd' PTS.snd.snd')
  have eq (x y : Pair) : cmp x y = true ↔ id x = id y := by
    simp only [cmp,Bool.and_eq_true,eqN_iff,id_eq,Prod.ext_iff]
  refine (CountProgram.Distinct.pts_keep cmp test).of_eq fun xs => ?_
  simpa only [List.map_id] using (CountProgram.Distinct.decode cmp id eq xs).symm

theorem pts_count (d : Bool) : PTS M fun q : Poset × List ℕ => count d q.1 q.2 :=
  PTS.length' ((PTS.map₂ (F := fun q : Poset × List ℕ => profile d q.1 q.2)
    PTS.snd (pts_profile d)).comp pts_distinct)

end HasseJump.Clique.Search.Cuts.Numeric
