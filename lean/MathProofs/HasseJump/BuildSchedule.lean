import MathProofs.HasseJump.ForestSchedule

/-! # Polynomial schedule construction from highest bags and bag parents -/
namespace HasseJump.ForestSchedule
open HasseTreedepth Param Refinement Relation

abbrev Data := List ℕ × List (List Bool) × List ℕ

def step (q : Data) (x y : ℕ) := decide (x = y) || entry q.2.1 x y

def relation (q : Data) (x y : ℕ) :=
  let a := q.1.getD x 0
  let b := q.1.getD y 0
  ((flood (step q) q.2.2 b).any fun z => decide (z = a)) &&
    (!decide (a = b) || !decide (x < y))

def parentId (l : List ℕ) := ((l.map (· + 1)).getD (l.length - 1) 0)

def build (q : Data) :=
  let l := List.range q.1.length
  (l.map fun x => parentId (path l (relation q) x), layout l (relation q))

private theorem map_order {V : Type} (f : V → ℕ) (r : ℕ → ℕ → Bool) (l : List V) :
    order (l.map f) r = (order l (fun x y => r (f x) (f y))).map f := by
  unfold order
  rw [List.foldl_map]
  apply List.foldl_hom (List.map f)
  intro b a
  simp only [splitAtTest,List.filter_map,List.map_append,Function.comp_def]

variable {n t : ℕ} {G : Fin n → Fin n → Prop}

/-- The code supplies one highest bag per vertex, the child-to-parent matrix
and a complete listing of node identifiers. -/
theorem build_correct (D : Decomposition G t) (e : D.Node ↪ ℕ)
    (nodes : List D.Node) (tot : ∀ i, i ∈ nodes) (q : Data)
    (homes : q.1 = (List.finRange n).map fun x => e (D.home x))
    (edges : ∀ i j, entry q.2.1 (e i) (e j) = true ↔ D.forest.parent i = some j)
    (ids : q.2.2 = nodes.map e) :
    ∃ (F : ElimForest (Fin n) G (D.height * (t+1))) (S : Schedule (Fin n)),
      IsSched F.parent S ∧ FollowsHomes D S ∧ build q = (Certificate.encode F.parent,mapS Fin.val S) := by
  have back (i j) : (flood (step q) q.2.2 (e j)).any (fun z => decide (z = e i)) = true ↔
      Anc D.forest.parent i j := by
    classical
    let p := fun u v => step q (e u) (e v)
    have m : flood (step q) q.2.2 (e j) = (flood p nodes j).map e := by
      rw [ids,flood,flood,List.foldl_map,show [e j] = [j].map e from rfl]
      apply List.foldl_hom (List.map e)
      intro w _
      simp only [grow,List.filter_map,List.any_map,Function.comp_def,p]
    rw [m]
    clear m
    simp only [List.any_map,Function.comp_def,List.any_eq_true,decide_eq_true_eq,
      e.injective.eq_iff,exists_eq_right]
    rw [flood_iff p nodes tot (by simp [p,step])]
    have h u v : p u v = true ↔ u = v ∨ D.forest.parent u = some v := by
      simp [p,step,e.injective.eq_iff,edges]
    constructor
    · intro r
      induction r with
      | refl => exact .refl
      | tail _ a ih =>
        rcases (h _ _).mp a with rfl | b
        · exact ih
        · exact ReflTransGen.tail ih b
    · intro r
      induction r with
      | refl => exact .refl
      | tail _ a ih => exact .tail ih ((h _ _).mpr (.inr a))
  have read (x : Fin n) : q.1.getD x.val 0 = e (D.home x) := by
    rw [homes,getD_of_lt _ (by simp)]
    simp
  obtain ⟨F,hF⟩ := forest_of_index D (Function.Embedding.refl _)
  let r := fun x y : Fin n => relation q x y
  have eq (x y) : r x y = true ↔ Anc F.parent x y := by
    rw [hF]
    simp only [r,relation,read,Bool.and_eq_true,back,Bool.or_eq_true,Bool.not_eq_true',
      decide_eq_false_iff_not,e.injective.eq_iff,not_lt,imp_iff_not_or]
    rfl
  let l := List.finRange n
  have hs := correct F l (List.nodup_finRange _) (by simp [l]) r eq
  refine ⟨F,layout l r,hs,?_,?_⟩
  · intro a ha y hy
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
    exact ((hF x y).mp ((eq x y).mp (Bool.and_eq_true_iff.mp (List.mem_filter.mp hy).2).1)).1
  have hv : List.range q.1.length = l.map Fin.val := by
    apply List.ext_getElem <;> simp [homes,l]
  have mp (x : Fin n) : path (l.map Fin.val) (relation q) x.val = (path l r x).map Fin.val := by
    rw [path,map_order,List.filter_map]
    simp only [Function.comp_def,Fin.val_inj,path,r,flip]
    rfl
  have par (x : Fin n) : parentId ((path l r x).map Fin.val) = Certificate.ptr F.parent x := by
    have hx : (x,path l r x) ∈ layout l r :=
      List.mem_map.mpr ⟨x,(perm _ l l).mem_iff.mpr (by simp [l]),rfl⟩
    have hc : Chain F.parent x (path l r x) := hs.chain _ hx
    generalize path l r x = a at hc ⊢
    cases hc with
    | root _ h => simp [parentId,Certificate.ptr,h]
    | cons y _ a h _ =>
      simp [parentId,Certificate.ptr,h,List.getD_eq_getElem?_getD]
  unfold build
  dsimp only
  rw [hv,layout,map_order]
  simp only [List.map_map,Function.comp_def,mp,par,Certificate.encode,mapS,layout]
  rfl
end HasseJump.ForestSchedule
