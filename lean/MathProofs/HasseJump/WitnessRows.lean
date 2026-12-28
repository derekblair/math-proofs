import MathProofs.HasseJump.JumpWitnessCheck

/-! # Reading a received extension using only numerical lists and rows -/

namespace HasseJump.Frontier.Transfer.Traversal.WitnessRows
open HasseTreedepth Param Finset

/-- Inspect the earlier indices of each position. Defaults are never read. -/
def avoids (r : ℕ → ℕ → Bool) (l : List ℕ) : Bool :=
  (List.range l.length).all fun j =>
    (List.range j).all fun i => !r (l.getD i 0) (l.getD j 0)

theorem avoids_iff (r : ℕ → ℕ → Bool) (l : List ℕ) :
    avoids r l = true ↔ l.Pairwise (fun x y => ¬ r x y = true) := by
  simp only [avoids,List.all_eq_true,List.mem_range,Bool.not_eq_true',Bool.eq_false_iff]
  constructor
  · intro h
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj lt
    have a := h j hj i lt
    rwa [getD_of_lt 0 hi,getD_of_lt 0 hj] at a
  · intro h j hj i lt
    have hi := lt.trans hj
    rw [getD_of_lt 0 hi,getD_of_lt 0 hj]
    exact List.pairwise_iff_getElem.mp h (i := i) (j := j) hi hj lt

def coversAll (n : ℕ) (l : List ℕ) : Bool :=
  (List.range n).all fun i => l.any fun j => decide (j = i)

theorem coversAll_iff {n : ℕ} (v : List (Fin n)) :
    coversAll n (v.map Fin.val) = true ↔ ∀ x, x ∈ v ↔ x ∈ (univ : Finset (Fin n)) := by
  simp only [coversAll,List.all_eq_true,List.mem_range,List.any_eq_true,decide_eq_true_eq]
  constructor
  · intro h x
    refine ⟨fun _ => mem_univ _,fun _ => ?_⟩
    obtain ⟨_,hy,rfl⟩ := h x.val x.isLt
    obtain ⟨y,m,e⟩ := List.mem_map.mp hy
    exact (show y = x from Fin.ext e) ▸ m
  · intro h i hi
    let x : Fin n := ⟨i,hi⟩
    exact ⟨i,List.mem_map.mpr ⟨x,(h x).mpr (mem_univ x),rfl⟩,rfl⟩

variable (P : Poset)

def ordered (l : List ℕ) : Bool :=
  (avoids (fun x y => decide (x = y)) l && coversAll P.code.N l) &&
    avoids (fun x y => entry (rowsOf P.code.lt) y x) l

theorem ordered_iff (v : List (Fin P.code.N)) :
    ordered P (v.map Fin.val) = true ↔ v ∈ exts P.code.rel univ := by
  have nd : avoids (fun x y => decide (x = y)) (v.map Fin.val) = true ↔ v.Nodup := by
    rw [avoids_iff,List.pairwise_map]
    simp only [decide_eq_true_eq,Fin.val_inj] <;> rfl
  have back (x y : Fin P.code.N) :
      entry (rowsOf P.code.lt) y.val x.val = P.code.lt y x :=
    entry_rowsOf P.code y.isLt x.isLt
  rw [ordered,Bool.and_eq_true,Bool.and_eq_true,nd,coversAll_iff,avoids_iff,
    List.pairwise_map,mem_exts,IsExt,and_assoc]
  simp only [back,PosetCode.rel]

private theorem bounded {n : ℕ} (l : List ℕ) (h : ∀ i ∈ l, i < n) :
    ∃ v : List (Fin n), l = v.map Fin.val := by
  induction l with
  | nil => exact ⟨[],rfl⟩
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.forall_mem_cons.mp h
    obtain ⟨v,eq⟩ := ih hl
    exact ⟨⟨i,hi⟩ :: v,congrArg (List.cons i) eq⟩

theorem report_count (v : List (Fin P.code.N)) :
    (report (P,v.map Fin.val)).1 = jumps (R := P.code.rel) v := by
  have same : bumps (fun i j => entry (rowsOf P.code.lt) i j) (v.map Fin.val) =
      bumps P.code.rel v := by
    refine bumps_map Fin.val (fun i _ j _ => ?_)
    simp only [entry_rowsOf P.code i.isLt j.isLt,PosetCode.rel]
  change (v.map Fin.val).length - 1 - scanBumps (rowsOf P.code.lt) (v.map Fin.val) = _
  rw [List.length_map,scanBumps_eq,same,jumps]

def inspectList (q : ℕ × List ℕ) : Bool :=
  (q.2.all fun i => decide (i < P.code.N)) &&
    (ordered P q.2 && decide (q.1 = (report (P,q.2)).1))

theorem inspectList_eq (q : ℕ × List ℕ) : inspectList P q = witnessBit P q := by
  apply Bool.eq_iff_iff.mpr
  simp only [inspectList,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,witnessBit_iff]
  constructor
  · rintro ⟨ok,ord,count⟩
    obtain ⟨v,eq⟩ := bounded q.2 ok
    rw [eq] at ord count
    exact ⟨v,(ordered_iff P v).mp ord,eq,count.trans (report_count P v)⟩
  · rintro ⟨v,hv,eq,count⟩
    rw [eq,ordered_iff,report_count]
    refine ⟨?_,hv,count⟩
    intro i hi
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hi
    exact x.isLt

end HasseJump.Frontier.Transfer.Traversal.WitnessRows
