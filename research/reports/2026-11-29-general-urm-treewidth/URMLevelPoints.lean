import URMLevelCodes

namespace URMForestLift.Reduction.Cut.Census
open Finset URMSignedRank.Fiber
open Summary.Bits Summary.Bits.Program URMTreewidth
variable {b : ℕ}

abbrev Point (b : ℕ) := Bundle b × Profile

def points (ps : List (Bundle b)) := ps.flatMap fun p => p.levels.map (Prod.mk p)

theorem listed {ps : List (Bundle b)} {x : Point b} (h : x ∈ points ps) : x.1 ∈ ps := by
  obtain ⟨p,hp,m⟩ := List.mem_flatMap.mp h
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp m
  exact hp

theorem commute {I J X : Type} (is₀ : List I) (js : List J) (g : I → J → List X) :
    (is₀.flatMap fun i => js.flatMap (g i)).Perm
      (js.flatMap fun j => is₀.flatMap fun i => g i j) := by
  induction is₀ with
  | nil => simp
  | cons i is₀ ih =>
    rw [List.flatMap_cons]
    exact ((List.Perm.refl _).append ih).trans
      (Blocks.separate js (fun j => (i::is₀).flatMap fun z => g z j)
        (g i) (fun j => is₀.flatMap fun z => g z j)
        (fun j => by rw [List.flatMap_cons]; exact List.Perm.refl _)).symm

def rise (i : Fin b) (x : Point b) : List (Point b) :=
  (insertCodes x.1.state.2.2).flatMap fun c =>
    choices x.2 [true] (addMoves _ c) (some (Prod.mk (Bundle.activate i x.1 c)))

def joinEmit (p q : Bundle b) (c : ↥(RowJoin.orders p.state.2.2 q.state.2.2)) :=
  let s := p.state.2.2
  let t := q.state.2.2
  let v := retained (RowJoin.leftValues s t c ∪ RowJoin.rightValues s t c)
    (RowJoin.remaining s t c)
  (RowJoin.combine s t c).map fun z => fun l => (Bundle.combine p q c z,URMSignedRank.Fiber.project l v)

def cross (x y : Point b) : List (Point b) :=
  (joinCodes x.1.state.2.2 y.1.state.2.2).flatMap fun c =>
    choices x.2 y.2 (RowJoin.visibleMerge _ _ c) (joinEmit x.1 y.1 c)

theorem rise_eq (i : Fin b) (p : Bundle b) :
    (p.levels.flatMap fun l => rise i (p,l)).Perm
      (points ((insertCodes p.state.2.2).map (Bundle.activate i p))) := by
  unfold rise points
  rw [Bundle.after_map]
  refine (commute p.levels (insertCodes p.state.2.2) (fun l c =>
    choices l [true] (addMoves _ c) (some (Prod.mk (Bundle.activate i p c))))).trans ?_
  apply Blocks.reindex
  intro c _
  simp only [choices,Bundle.activate,mergeProfiles,List.flatMap_cons,List.flatMap_nil,
    List.append_nil,Blocks.mapped,addMoves] <;> exact List.Perm.refl _

theorem empty_blocks {A B : Type} (xs : List A) :
    (xs.flatMap fun _ => ([] : List B)) = [] := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.flatMap_cons,ih,List.nil_append]

theorem cross_eq (p q : Bundle b) :
    (p.levels.flatMap fun l => q.levels.flatMap fun r => cross (p,l) (q,r)).Perm
      (points (Bundle.merge p q)) := by
  let cs := joinCodes p.state.2.2 q.state.2.2
  let F := fun l r c => choices l r (RowJoin.visibleMerge _ _ c) (joinEmit p q c)
  change (p.levels.flatMap fun l => q.levels.flatMap fun r => cs.flatMap (F l r)).Perm _
  refine (Blocks.reindex p.levels _ (fun l => cs.flatMap fun c =>
    q.levels.flatMap fun r => F l r c) (fun l _ => commute _ _ (F l))).trans ?_
  refine (commute p.levels cs (fun l c => q.levels.flatMap fun r => F l r c)).trans ?_
  unfold Bundle.merge
  change List.Perm _ (points (cs.filterMap fun c =>
    (RowJoin.combine p.state.2.2 q.state.2.2 c).map (Bundle.combine p q c)))
  generalize cs = codes
  induction codes with
  | nil => exact List.Perm.refl _
  | cons c rest ih =>
    cases hz : RowJoin.combine p.state.2.2 q.state.2.2 c with
    | none =>
      simpa only [List.flatMap_cons,List.filterMap_cons,hz,Option.map_none,
        F,joinEmit,choices,empty_blocks,List.nil_append] using ih
    | some z =>
      simp only [List.flatMap_cons,List.filterMap_cons,hz,Option.map_some]
      unfold points at ih ⊢
      rw [List.flatMap_cons]
      refine List.Perm.append ?_ ih
      simp only [F,joinEmit,hz,Option.map_some,choices,Bundle.combine,trim,
        mergeProfiles,List.map_map,Blocks.mapped,Function.comp_def,RowJoin.visibleMerge] <;>
        exact List.Perm.refl _

theorem cross_blocks (xs ys : List (Bundle b)) :
    ((points xs).flatMap fun x => (points ys).flatMap (cross x)).Perm
      (points (xs.flatMap fun p => ys.flatMap (Bundle.merge p))) := by
  unfold points
  simp only [Blocks.regroup,Bundle.after_map]
  apply Blocks.reindex
  intro p _
  refine (commute p.levels ys (fun l q => q.levels.flatMap
    fun r => cross (p,l) (q,r))).trans ?_
  exact Blocks.reindex ys _ _ (fun q _ => cross_eq p q)

def reduce (x : Point b) (K : Finset ℕ) (v : ℤ) (d : ℕ) (o : Option (Output.Entry b)) :=
  o.toList.map fun z => (Bundle.shrink x.1 K v d z,
    URMSignedRank.Fiber.project x.2 (retained (liveRanks x.1.state.2.2) K))

theorem reduce_eq (p : Bundle b) (K : Finset ℕ) (v : ℤ) (d : ℕ)
    (o : Option (Output.Entry b)) :
    (p.levels.flatMap fun l => reduce (p,l) K v d o) =
      points (o.toList.map (Bundle.shrink p K v d)) := by
  cases o with
  | none => simp [reduce,points]
  | some z =>
    have aux {T X : Type} (xs : List T) (g : T → X) :
        (xs.flatMap fun l => [g l]) = xs.map g := by
      induction xs <;> simp_all
    change (p.levels.flatMap fun l => [(Bundle.shrink p K v d z,
      URMSignedRank.Fiber.project l (retained (liveRanks p.state.2.2) K))]) = points [Bundle.shrink p K v d z]
    rw [aux]
    simp only [points,List.flatMap_cons,List.flatMap_nil,List.append_nil,Bundle.shrink,trim,
      List.map_map,Function.comp_def]

end URMForestLift.Reduction.Cut.Census
#print axioms URMForestLift.Reduction.Cut.Census.listed
#print axioms URMForestLift.Reduction.Cut.Census.commute
#print axioms URMForestLift.Reduction.Cut.Census.rise_eq
#print axioms URMForestLift.Reduction.Cut.Census.empty_blocks
#print axioms URMForestLift.Reduction.Cut.Census.cross_eq
#print axioms URMForestLift.Reduction.Cut.Census.cross_blocks
#print axioms URMForestLift.Reduction.Cut.Census.reduce_eq
