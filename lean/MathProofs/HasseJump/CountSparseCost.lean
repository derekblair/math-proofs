import MathProofs.HasseJump.CountSparseRun

/-! # Output-sensitive cost of forming the sparse window

Every step offers zero. Thus every decoded value in any prefix of the
fold survives to the end, even if its particular representation changes.
The number of final values enters only the bound, never the input.
-/

namespace HasseJump.CountProgram.Window.Scores
open HasseTreedepth Param
open Frontier.Transfer (listBudget listBudget_bound)

variable (x : Input)

private theorem short_options (i : ℕ) : ∀ a ∈ options x i, Short (csize x.2+2) a := by
  intro a h
  rcases List.mem_cons.mp h with rfl | m
  · exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp m
  exact short_read _ _ _

private theorem short_fold (ix : List ℕ) :
    ∀ a ∈ ix.foldl (advance x) [([],[])], Short (csize x.2+2+ix.length) a := by
  induction ix using List.reverseRecOn with
  | nil =>
    intro a h
    rw [List.foldl_nil,List.mem_singleton] at h
    subst a
    exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  | append_singleton ix i ih =>
    rw [List.foldl_append,List.foldl_cons,List.foldl_nil,List.length_append,
      List.length_cons,List.length_nil,← Nat.add_assoc]
    intro a h
    unfold advance at h
    obtain ⟨u,hu,m⟩ := List.mem_flatMap.mp (Distinct.subset equal _ a h)
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp m
    obtain ⟨l,r⟩ := short_options x i u hu
    exact short_plus ⟨l.trans (Nat.le_add_right _ _),r.trans (Nat.le_add_right _ _)⟩
      (ih v hv)

private theorem persists (ix : List ℕ) (t : List Pair) :
    support t ⊆ support (ix.foldl (advance x) t) := by
  induction ix generalizing t with
  | nil => exact Finset.Subset.refl _
  | cons i ix ih => exact Finset.Subset.trans (advance_extends x t i) (ih _)

def order := (List.range x.1).reverse

def partialSums (k : ℕ) := ((order x).take k).foldl (advance x) [([],[])]

theorem partial_length (k : ℕ) : (partialSums x k).length ≤ count x := by
  have nd : ((partialSums x k).map decode).Nodup := by
    have h := scan_nodup x ((order x).take k).reverse
    rw [scan,List.reverse_reverse] at h
    exact h
  have sub : support (partialSums x k) ⊆ support (generate x) := by
    have h := persists x ((order x).drop k) (partialSums x k)
    unfold partialSums at h
    rw [← List.foldl_append,List.take_append_drop] at h
    exact h
  have h := Finset.card_le_card sub
  rw [generate_eq,support,List.toFinset_card_of_nodup nd,List.length_map] at h
  exact h

def space := listBudget (count x) (6*(csize x.2+2+x.1)+3)

theorem partial_size (k : ℕ) : csize (partialSums x k) ≤ space x := by
  apply listBudget_bound (partial_length x k)
  intro a ha
  have h := short_size (short_fold x ((order x).take k) a ha)
  rw [List.length_take,order,List.length_reverse,List.length_range] at h
  omega

theorem generate_size : csize (generate x) ≤ space x := by
  have h := partial_size x (order x).length
  rw [partialSums,List.take_length] at h
  exact h

variable {M : CostModel}

theorem pts_options : PTS M fun q : Input × ℕ => options q.1 q.2 :=
  PTS.cons' (PTS.const ([],[])) (PTS.map₂
    (F := fun q : Input × ℕ => readWeight q.1.2 q.2)
    (PTS.range' PTS.fst.fst') (pts_read PTS.fst.fst'.snd' PTS.fst.snd' PTS.snd))

theorem pts_advance : PTS M fun q : Input × List Pair × ℕ => advance q.1 q.2.1 q.2.2 := by
  have opts : PTS M fun q : Input × List Pair × ℕ => options q.1 q.2.2 :=
    (PTS.fst.pair PTS.snd.snd').comp pts_options
  have terms : PTS M fun q : (Input × List Pair × ℕ) × Pair => q.1.2.1.map (plus q.2) :=
    PTS.map₂ (F := fun q : (Input × List Pair × ℕ) × Pair => plus q.2) PTS.fst.snd'.fst' (pts_plus PTS.fst.snd' PTS.snd)
  exact (PTS.flatMap₂ (F := fun (q : Input × List Pair × ℕ) a => q.2.1.map (plus a)) opts terms).comp
    (Distinct.pts_keep equal pts_equal)

def extent := x.1 + csize x.2 + count x

private theorem space_poly : PolyIn space extent := by
  have self : PolyIn extent extent := PolyIn.self
  have n : PolyIn (fun y : Input => y.1) extent := self.mono fun y => by unfold extent; omega
  have w : PolyIn (fun y : Input => csize y.2) extent := self.mono fun y => by unfold extent; omega
  have h : PolyIn count extent := self.mono fun _ => Nat.le_add_left _ _
  have d := ((PolyIn.const 6).mul ((w.add (PolyIn.const 2)).add n)).add (PolyIn.const 3)
  exact ((h.mul d).add h).add (PolyIn.const 1)

theorem size_poly : PolyIn (fun y => csize (generate y)) extent :=
  space_poly.mono generate_size

theorem generate_time (M : CostModel) :
    ∃ time, M.Runs generate time ∧ PolyIn time extent := by
  have rev : PTS M order := Frontier.pts_reverse (PTS.range' PTS.fst)
  obtain ⟨_,C,e,init,run⟩ := runs_foldl_bound (M := M) pts_advance
    (E := fun y : Input => y) (I := fun _ => [([],[])]) (L := order)
    PTS.ident (PTS.const _) rev
  have self : PolyIn extent extent := PolyIn.self
  have data : PolyIn (fun y : Input => csize y) extent := by
    refine (self.add (PolyIn.const 2)).mono fun y => ?_
    change csize (y.1,y.2) ≤ extent y + 2
    rw [csize_prod,csize_nat,extent]
    omega
  have items := PolyIn.comp (f := fun y : Input => y) rev.2 data
  have len : PolyIn (fun y => (order y).length) extent := items.mono fun _ => length_le_csize _
  have arg := ((data.add space_poly).add items).add (PolyIn.const 2)
  have outer : PolyIn (fun z : ℕ => C * (z+1)^e) (fun z => z) := ⟨C,e,fun _ => le_rfl⟩
  have step := PolyIn.comp (f := fun y : Input => csize y + space y + csize (order y) + 2) outer arg
  exact ⟨_,run space (fun y k _ => partial_size y k),
    (PolyIn.comp (f := fun y : Input => y) init data).add
      (((len.mul step).add len).add (PolyIn.const 1))⟩

end HasseJump.CountProgram.Window.Scores
