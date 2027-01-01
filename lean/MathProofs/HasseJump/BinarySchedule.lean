import MathProofs.HasseJump.BinaryNode
import MathProofs.HasseJump.BinaryRecovery

/-! # Full binary execution on explicit universes -/
namespace HasseJump.Binary
open HasseTreedepth Param

abbrev Input := Matrix × List (List State) × Graph × Schedule ℕ
def advance (q : Input) (st : List Rows) (i : ℕ) :=
  let S := q.2.2.2
  let p := S.getD i (0, [])
  let kids := (List.range i).filter fun j => isChild 0 S j i
  st ++ [node (weight q.1) (fun k => q.2.1.getD k []) (entry q.2.2.1) p.1 p.2
    (kids.map fun j => st.getD j [])]

def memory (q : Input) := (List.range q.2.2.2.length).foldl (advance q) []
def execute (q : Input) :=
  compute (weight q.1) (fun k => q.2.1.getD k []) (entry q.2.2.1) 0 q.2.2.2

def budget (n k : ℕ) := n+2+k*(2*n+3)

private theorem next (q : Input) (st : List Rows) (k i : ℕ) (hi : i ≤ csize q)
    (h : ∀ t ∈ st, Fits (csize q+1) (budget (csize q) k) t) :
    ∀ t ∈ advance q st i, Fits (csize q+1) (budget (csize q) (k+1)) t := by
  let S := q.2.2.2
  let p := S.getD i (0, [])
  let kids := (List.range i).filter fun j => isChild 0 S j i
  let u := q.2.1.getD (p.2.length + 1) []
  have hu : csize u ≤ csize q+1 :=
    (csize_getD_nil _ _).trans (Nat.succ_le_succ ((csize_fst_le _).trans (csize_snd_le q)))
  have hs : csize S ≤ csize q :=
    (csize_snd_le _).trans ((csize_snd_le _).trans (csize_snd_le q))
  have hp : p.2.length ≤ csize q+3 :=
    (length_le_csize _).trans ((csize_snd_le p).trans
      ((csize_getD_le S i (0, [])).trans (Nat.add_le_add_right hs 3)))
  have hk : kids.length ≤ i := (List.length_filter_le _ _).trans_eq List.length_range
  let l := kids.map fun j => st.getD j []
  have hl : ∀ c ∈ l, Fits (csize q+1) (budget (csize q) k) c := by
    intro c hc
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hc
    rw [List.getD_eq_getElem?_getD]
    cases he : st[j]? with
    | none => exact ⟨Nat.zero_le _, by simp⟩
    | some t => exact h t (List.mem_of_getElem? he)
  have ht := fits_children hu (fits_start hu) l hl
  have hw := csize_fst_le q
  have hb : csize q.1 + 2 ≤ budget (csize q) k + l.length := by unfold budget; omega
  have ha := fits_arcs hu ht hb q.2.2.1 (p.2 ++ [p.1]) p.1
    (List.range ((p.2 ++ [p.1]).length-1))
  intro t ht'
  rcases List.mem_append.mp ht' with h'|h'
  · apply (h t h').mono
    simp only [budget, Nat.add_mul, one_mul]
    omega
  · obtain rfl := List.mem_singleton.mp h'
    apply ha.mono
    simp only [budget, Nat.add_mul, one_mul, l, List.length_map, List.length_range,
      List.length_append, List.length_cons, List.length_nil]
    omega

private theorem memory_bound (q : Input) (k : ℕ) :
    let n := csize q
    let m := budget n n
    csize (((List.range q.2.2.2.length).take k).foldl (advance q) []) ≤
      n * ((n+1) * (n+1+3*m+2) + (n+1) + 1) + n + 1 := by
  let n := csize q
  have hn : q.2.2.2.length ≤ n := (length_le_csize _).trans
    ((csize_snd_le _).trans ((csize_snd_le _).trans (csize_snd_le q)))
  have inv (j : ℕ) (hj : j ≤ n) :
      ((List.range j).foldl (advance q) []).length = j ∧
      ∀ t ∈ (List.range j).foldl (advance q) [], Fits (n+1) (budget n j) t := by
    induction j with
    | zero => simp
    | succ j ih =>
      obtain ⟨a,b⟩ := ih (by omega)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact ⟨by simp [advance, a], next q _ j j (by omega) b⟩
  rw [List.take_range]
  have hmin : min k q.2.2.2.length ≤ n := (min_le_right _ _).trans hn
  obtain ⟨a,b⟩ := inv _ hmin
  have hs := sum_map_le_of_mem (fun t ht =>
    ((b t ht).mono (Nat.add_le_add_left (Nat.mul_le_mul_right (2*n+3) hmin) (n+2))).size)
  rw [csize_list, a]
  rw [a] at hs
  exact Nat.add_le_add (Nat.add_le_add (hs.trans (Nat.mul_le_mul_right _ hmin)) hmin) le_rfl

variable {M : CostModel}

theorem pts_advance :
    PTS M fun x : Input × List Rows × ℕ => advance x.1 x.2.1 x.2.2 := by
  have q : PTS M fun x : Input × List Rows × ℕ => x.1 := PTS.fst
  have st : PTS M fun x : Input × List Rows × ℕ => x.2.1 := PTS.snd.fst'
  have i : PTS M fun x : Input × List Rows × ℕ => x.2.2 := PTS.snd.snd'
  have s := q.snd'.snd'.snd'
  have p := PTS.getD' s i (0, [])
  have kids : PTS M fun x : Input × List Rows × ℕ =>
      ((List.range x.2.2).filter fun j => isChild 0 x.1.2.2.2 j x.2.2).map fun j => x.2.1.getD j [] :=
    PTS.map₂ (F := fun x j => x.2.1.getD j [])
    (PTS.filter₂ (PTS.range' i) (pts_isChild (pts_up s) PTS.snd (pts_up i)))
    (PTS.getD' (pts_up st) PTS.snd [])
  exact PTS.append' st (PTS.cons' (pts_node q.fst' q.snd'.fst' q.snd'.snd'.fst'
    p.snd' p.fst' kids) (PTS.const []))

theorem pts_memory : PTS M memory := by
  have n : PolyIn (fun q : Input => csize q) csize := PolyIn.self
  have a := n.add (PolyIn.const 1)
  have b := (n.add (PolyIn.const 2)).add (n.mul (((PolyIn.const 2).mul n).add (PolyIn.const 3)))
  have r := ((a.mul ((a.add ((PolyIn.const 3).mul b)).add (PolyIn.const 2))).add a).add
    (PolyIn.const 1)
  exact pts_foldl_gen pts_advance PTS.ident (PTS.const [])
    (PTS.range' (PTS.length' PTS.snd.snd'.snd')) (((n.mul r).add n).add (PolyIn.const 1))
    fun q k _ => memory_bound q k

private theorem sum_length (l : List Word) (n : ℕ) (h : ∀ b ∈ l, b.length ≤ n)
    (a : Word) (ha : a.length ≤ n) : (l.foldl add a).length ≤ n + l.length := by
  induction l generalizing n a with
  | nil => exact ha
  | cons b l ih =>
    rw [List.length_cons, ← Nat.add_assoc, Nat.add_right_comm]
    apply ih (n+1) (fun _ hx => Nat.le_succ_of_le (h _ (List.mem_cons_of_mem _ hx)))
    rw [add_length]
    exact Nat.succ_le_succ (max_le ha (h _ List.mem_cons_self))

theorem pts_sum : PTS M fun l : List Word => l.foldl add [] := by
  have step : PTS M fun x : Unit × Word × Word => add x.2.1 x.2.2 :=
    pts_add PTS.snd.fst' PTS.snd.snd'
  apply pts_foldl_gen step (PTS.const ()) (PTS.const []) PTS.ident
    (((PolyIn.const 6).mul PolyIn.self).add (PolyIn.const 1))
  intro l k hk
  have h := sum_length (l.take k) (csize l)
    (fun _ hb => (length_le_csize _).trans (csize_le_of_mem (List.mem_of_mem_take hb)))
    [] (Nat.zero_le _)
  apply (csize_bools _).trans
  have := length_le_csize l
  rw [List.length_take] at h
  change 3 * ((l.take k).foldl add []).length + 1 ≤ 6 * csize l + 1
  omega

/-- Polynomial in explicit universes, schedule, cover rows and binary weight matrix. -/
theorem pts_execute : PTS M execute := by
  have s : PTS M fun q : Input => q.2.2.2 := PTS.snd.snd'.snd'
  have roots : PTS M fun q : Input => (List.range q.2.2.2.length).filter fun i =>
      decide ((q.2.2.2.getD i (0, [])).2.length = 0) :=
    PTS.filter₂ (PTS.range' (PTS.length' s))
      (PTS.eq' (PTS.length' (PTS.getD' (pts_up s) PTS.snd (0, [])).snd') (PTS.const 0))
  have scores : PTS M fun x : Input × ℕ => best (((memory x.1).getD x.2 []).map Prod.snd) :=
    (PTS.map₂ (F := fun _ e => e.2) (PTS.getD' (pts_up pts_memory) PTS.snd [])
      PTS.snd.snd').comp pts_best
  refine ((PTS.map₂ (F := fun q i => best (((memory q).getD i []).map Prod.snd)) roots scores).comp pts_sum).of_eq fun q => ?_
  simp only [execute, compute, beq_nat_eq_decide]
  rfl

end HasseJump.Binary
