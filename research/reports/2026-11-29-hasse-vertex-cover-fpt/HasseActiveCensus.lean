import HassePointSolver
import HasseChildFrame

/-! A forward scan of census counts pushes the last (active) coordinate first
in the completed target. -/
namespace HasseCounting.Stack.SampleSweep
open CoMoMRecursiveEvaluator CoMoMActualStep HasseVertexCoverFPT Arith Routines Reg
local notation:max v "[" k " ↦ " t "]" => Function.update v k t

theorem rows_number (r : ℕ) (p : Alphabet r → ℤ) (x : Alphabet r) :
    (Child.rows r p).reverse[(Exec.number r x).val]'(by
      rw [List.length_reverse, Child.rows_length]; exact (Exec.number r x).isLt) = p x := by
  induction r with
  | zero => exact nomatch x
  | succ r ih =>
    change Alphabet r ⊕ Unit at x
    simp only [Child.rows, List.reverse_cons]
    cases x with
    | inl y =>
      have hy : (Exec.number (r+1) (.inl y)).val < (Child.rows r (fun i => p (.inl i))).reverse.length := by
        rw [List.length_reverse, Child.rows_length]
        exact (Exec.number r y).isLt
      rw [List.getElem_append_left hy]
      exact ih _ y
    | inr u =>
      cases u
      have he : (Exec.number (r+1) (.inr ())).val = r := by
        change r + 0 = r
        rfl
      rw [List.getElem_append_right (by simp [Child.rows_length,he])]
      simp [he,Child.rows_length,active]

theorem census_rows (I : Input) (j : ℕ) :
    ((Loop.roundCensus I j).map (fun x : ℕ => (x : ℤ))).reverse =
      Child.rows _ (Points.roundP I j) := by
  suffices h : (Loop.roundCensus I j).map (fun x : ℕ => (x : ℤ)) =
      (Child.rows _ (Points.roundP I j)).reverse by rw [h,List.reverse_reverse]
  let o := Points.order I j
  change (Census.census o (types (Exec.core I).length) (Census.vertices I)).map (fun x : ℕ => (x : ℤ)) = _
  rw [← show o.length = (Exec.core I).length from Points.pick_length I j]
  apply List.ext_getElem
  · rw [List.length_map,Census.length_census,List.length_reverse,Child.rows_length]
  intro i hi _
  have h : i < types o.length := by rwa [List.length_map,Census.length_census] at hi
  rw [List.getElem_map,Census.census_tally o i h,Cons.tally_census]
  have e := rows_number _ (Points.roundP I j) ((Exec.number _).symm ⟨i,h⟩)
  simp only [Equiv.apply_symm_apply] at e
  exact e.symm

def packOne : Flow Reg :=
  .seq (moveRun source den) <|
  .seq (natWordFlow alu pw base den save one total tmp aux) <|
  .seq (dropAll den) (moveWord total (work 0) tmp)

def scanState (u : Context) (W k t : ℕ) (rest : List ℕ) (out : List Bool)
    (xs : List ℕ) (acc : List Bool) :=
  (bank u W k rest out)[point ↦ unary t][z ↦ enc W t][source ↦ ulist xs][work 0 ↦ acc]

def scanCost (w : ℕ) (xs : List ℕ) :=
  xs.sum * (9*(w+1)+13) + xs.length * (9*w+23) + 1

def targetWords (W : ℕ) (xs : List ℕ) :=
  (xs.reverse.map (fun x : ℕ => enc W x)).flatten

theorem scan_runs (u : Context) (w k t : ℕ) (rest : List ℕ) (out : List Bool)
    (xs : List ℕ) (acc : List Bool) :
    Runs (.loop (peekCode source) packOne) (scanState u (w+1) k t rest out xs acc)
      (scanState u (w+1) k t rest out List.nil (targetWords (w+1) xs ++ acc)) (scanCost w xs) := by
  induction xs generalizing acc with
  | nil =>
    simp only [scanCost,List.sum_nil,List.length_nil,zero_mul,zero_add]
    refine Runs.exit (Prod.ext rfl ?_)
    funext x; cases x <;> rfl
  | cons n xs ih =>
    let S := scanState u (w+1) k t rest out
    let v := S (n::xs) acc
    let q := v[source ↦ ulist xs][den ↦ unary n]
    have a1 := moveRun_runs (A := source) (B := den) (by decide)
      (s := v) (a := n) (r := ulist xs) rfl
    rw [show v den = List.nil from rfl,List.append_nil] at a1
    have a2 := natWordFlow_runs alu (W := pw) (W' := base) (N := den) (N' := save)
      (One := one) (C := total) (T := tmp) (T' := aux) (by decide) w n (s := q)
      rfl rfl rfl rfl rfl rfl (by
        intro A hA
        simp [Wiring.list,alu] at hA
        rcases hA with h|h|h|h|h|h|h <;> subst A <;> rfl) rfl rfl
    let e := enc (w+1) n
    have a3 := dropAll_eq (A := den) (unary n) (s := q[total ↦ e]) rfl
    have a4 := moveWord_runs (A := total) (B := work 0) (T := tmp) (by decide)
      e (s := q[total ↦ e][den ↦ List.nil]) rfl rfl
    have b1 := a1.seq (a2.seq (a3.seq a4))
    have eq : q[total ↦ e][den ↦ List.nil][total ↦ List.nil][work 0 ↦ e ++ acc] = S xs (e ++ acc) := by
      funext x
      cases x with
      | work i => by_cases hi : i = 0 <;> simp [q,v,S,scanState,hi]
      | _ => rfl
    change Runs packOne v (q[total ↦ e][den ↦ List.nil][total ↦ List.nil][work 0 ↦ e ++ acc]) _ at b1
    rw [eq] at b1
    refine (Runs.again (Census.peek_ulist_cons source n xs (s := v) rfl) b1
      (ih (e ++ acc))).congr ?_ ?_
    · simp [targetWords,e,List.append_assoc]
    · simp only [scanCost,List.sum_cons,List.length_cons,length_unary,e,enc_length]
      ring

def packCensus : Flow Reg :=
  .seq (copyWord counts source tmp aux) (.loop (peekCode source) packOne)

theorem packCensus_runs (I : Input) (j w k t : ℕ) (rest : List ℕ) (out : List Bool) :
    let v := (bank (context I j) (w+1) k rest out)[point ↦ unary t][z ↦ enc (w+1) t]
    Runs packCensus v (v[work 0 ↦ Child.packed (w+1) _ (Points.roundP I j)])
      (3*(I.n + types (Exec.core I).length)+3 +
        (I.n*(9*(w+1)+13) + types (Exec.core I).length*(9*w+23) + 1)) := by
  let v := (bank (context I j) (w+1) k rest out)[point ↦ unary t][z ↦ enc (w+1) t]
  let xs := Loop.roundCensus I j
  have cp := copyWord_runs (A := counts) (B := source) (T := tmp) (T' := aux)
    (by decide) (s := v) rfl rfl
  rw [show v counts = ulist xs from rfl,show v source = List.nil from rfl,List.append_nil] at cp
  have eq : v[source ↦ ulist xs] = scanState (context I j) (w+1) k t rest out xs List.nil := by
    funext x
    cases x with
    | work i => by_cases hi : i = 0 <;> simp [scanState,v,hi,bank]
    | _ => rfl
  rw [eq] at cp
  refine (cp.seq (scan_runs _ w k t rest out xs List.nil)).congr ?_ ?_
  · rw [List.append_nil,Child.packed,← census_rows]
    simp only [← List.map_reverse,List.map_map,Function.comp_def]
    funext x
    cases x with
    | work i => by_cases hi : i = 0 <;> simp [scanState,hi,targetWords,xs]
    | _ => rfl
  · rw [length_ulist,scanCost]
    simp only [xs,Loop.sum_roundCensus,Loop.length_roundCensus]

end HasseCounting.Stack.SampleSweep
