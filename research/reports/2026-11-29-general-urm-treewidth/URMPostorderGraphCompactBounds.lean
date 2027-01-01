import URMPostorderGraphCompact

/-!
Count the distinct compact words in an actual signed table, including
those at internal nodes. Use this smaller limit in the postorder work
bound. The bitmap still has exponentially many bits in the slot count.
-/
set_option autoImplicit false
namespace URMBitRun.Graph.Compact
open Profiles
open Typed (solve probe)
open Script (Code)
variable {p w t : Nat} {es : List (Row p w)}

/-- For any two subfiles in enumeration order, the second has a
slot absent from the first. -/
private theorem separate {α : Type} (l : List α) (nd : l.Nodup) :
    (∀ xs ∈ Reference.subfiles l, xs ⊆ l) ∧
    (Reference.subfiles l).Pairwise (fun xs ys => ∃ i ∈ ys, i ∉ xs) := by
  induction l with
  | nil => simp [Reference.subfiles]
  | cons a l ih =>
    rw [List.nodup_cons] at nd
    obtain ⟨sub,sep⟩ := ih nd.2
    rw [Reference.subfiles,List.pairwise_append]
    refine ⟨?_,sep,List.pairwise_map.mpr (sep.imp_of_mem ?_),?_⟩
    · intro xs h i hi
      rcases List.mem_append.mp h with m | m
      · exact List.mem_cons_of_mem _ (sub xs m hi)
      obtain ⟨ys,hy,rfl⟩ := List.mem_map.mp m
      rcases List.mem_cons.mp hi with rfl | m
      · exact List.mem_cons_self
      exact List.mem_cons_of_mem _ (sub ys hy m)
    · intro xs ys _ hy h
      obtain ⟨i,m,n⟩ := h
      have ne : i ≠ a := fun e => nd.1 (e ▸ sub ys hy m)
      exact ⟨i,List.mem_cons_of_mem _ m,fun hit => (List.mem_cons.mp hit).elim ne n⟩
    · intro xs h ys hy
      obtain ⟨zs,_,rfl⟩ := List.mem_map.mp hy
      exact ⟨a,List.mem_cons_self,fun m => nd.1 (sub xs h m)⟩

theorem loadsNodup (t : Nat) : (loads t).Nodup := by
  unfold loads List.Nodup
  apply List.pairwise_map.mpr
  apply (separate _ (List.nodup_finRange (t+1))).2.imp
  intro xs ys h eq
  obtain ⟨i,m,n⟩ := h
  have e := congrFun eq i
  simp [m,n] at e

def limit (t : Nat) := 1+2^(t+1)

theorem directory {x : Key t} (hx : Valid x) : x.2.length ≤ limit t := by
  have nd : ((loads t).filter fun y => decide ((y,true) ∈ x.2)).Nodup :=
    List.filter_sublist.nodup (loadsNodup t)
  have one := nd.length_le_of_subset (l₂ := [x.1]) (fun y m =>
    List.mem_singleton.mpr ((hx.2.2 y).mp (of_decide_eq_true (List.mem_filter.mp m).2)))
  rw [← hx.2.1,normal,catalog,List.filter_append,List.filter_map,List.filter_map,
    List.length_append,List.length_map,List.length_map]
  exact Nat.add_le_add one (Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq (sizes t).1))

theorem localSizes {x y : Key t} (hx : Valid x) (hy : Valid y)
    (i j : Fin (t+1)) (b : Bool) :
    (trim i x.1 x.2).length ≤ limit t ∧
    (alternatives i j b x.2).length ≤ 2*limit t ∧
    (product x.2 y.2).length ≤ limit t*limit t := by
  have count : (alternatives i j b x.2).length = 2*x.2.length := by
    rw [alternatives,List.length_flatMap]
    simp only [List.length_map,List.map_const',List.sum_replicate_nat]
    exact Nat.mul_comm _ _
  rw [trim,List.length_map,count,pairSize]
  exact ⟨Nat.le_trans (List.length_filter_le _ _) (directory hx),
    Nat.mul_le_mul_left _ (directory hx),Nat.mul_le_mul (directory hx) (directory hy)⟩

theorem keyValid (f : Degree.Choice p w) (d : Code p w t) (ok : Live f d) :
    Valid (key f d) := by
  induction d with
  | leaf => exact initialValid _
  | add _ _ _ ih => exact ih ok
  | drop _ i _ ih => exact forgetValid i (ih ok)
  | edge e i j d ih =>
    exact introduceValid i j (f e) (ih ((live_edge ..).mp ok).1) (bit f ok)
  | join l r il ir =>
    obtain ⟨a,b,_⟩ := (live_join ..).mp ok
    exact combineValid (il a) (ir b) (bit f ok)

theorem rows (d : Code p w t) (nd : Fresh d) :
    (solve (alg t) d).length ≤ 2^(size t) := by
  let xs := (solve (alg t) d).map Prod.fst
  let tag := fun x : Key t => (encode x).toFin
  have good (x) (m : x ∈ xs) : Valid x := by
    obtain ⟨a,ma,rfl⟩ := List.mem_map.mp m
    obtain ⟨f,ok,rfl⟩ := realized d nd a ma
    exact keyValid f d ok
  have inj : (xs.map tag).Nodup := by
    unfold List.Nodup
    apply List.pairwise_map.mpr
    exact List.Pairwise.imp_of_mem (R := fun x y => x ≠ y)
      (fun a b ne eq => ne ((inject (good _ a) (good _ b)).mp (BitVec.toFin_inj.mp eq)))
      (distinct d)
  have h := inj.length_le_of_subset (show xs.map tag ⊆ List.finRange (2^(size t)) from
    fun i _ => List.mem_finRange i)
  simpa only [xs,List.length_map,List.length_finRange] using h

theorem costs (h : Simple.Promise es) :
    let t := width es
    let D := (tree es).nodes
    let r := Work.run (alg t) (tree es)
    r.rows = solve (alg t) (tree es) ∧
    probe (initial t) r.rows = Reference.solve es ∧
    Work.Bound (2^(size t)) D r.cost ∧
    D ≤ URMSeparator.Slots.budget es.length t ∧
    t ≤ 4*(URMSeparator.Build.treewidth names es+1) := by
  intro t D r
  obtain ⟨same,answer,_,nodes,slots⟩ := Profiles.costs h
  have pos : 1 ≤ 2^(size t) := Nat.pow_pos (by decide)
  exact ⟨same,answer,Work.tree (alg t) (binary t) pos rows
    (tree es) (Simple.root h).2.2.2.1,nodes,slots⟩

def Room (t : Nat) := size t ≤ Width.key (t+1)

theorem nine (t : Nat) (h : t+1 ≤ 9) : Room t := by
  have : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> unfold Room <;> decide

theorem ten : ¬Room 9 := by unfold Room; decide

end URMBitRun.Graph.Compact

#print axioms URMBitRun.Graph.Compact.loadsNodup
#print axioms URMBitRun.Graph.Compact.directory
#print axioms URMBitRun.Graph.Compact.localSizes
#print axioms URMBitRun.Graph.Compact.keyValid
#print axioms URMBitRun.Graph.Compact.rows
#print axioms URMBitRun.Graph.Compact.costs
#print axioms URMBitRun.Graph.Compact.nine
#print axioms URMBitRun.Graph.Compact.ten
