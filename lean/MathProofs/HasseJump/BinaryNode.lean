import MathProofs.HasseJump.BinaryBounds

/-! # Cost of folding child tables and introducing a bag's arcs -/
namespace HasseJump.Binary
open HasseTreedepth Param

abbrev Matrix := List (List Word)
abbrev Graph := List (List Bool)
def weight (W : Matrix) (e : ℕ × ℕ) := (W.getD e.1 []).getD e.2 []

def arc (W : Matrix) (u : List State) (R : Graph) (B : List ℕ) (v : ℕ) (t : Rows) (k : ℕ) :=
  let x := B.getD k v
  bif entry R v x then introduce (weight W (v,x)) u (B.length-1) k t
  else bif entry R x v then introduce (weight W (x,v)) u k (B.length-1) t else t

def child (u : List State) (t c : Rows) := combine u t (shrink c)

variable {u : List State} {n m : ℕ} {t : Rows} {W : Matrix}

theorem fits_children (hu : csize u ≤ n) (ht : Fits n m t) (l : List Rows)
    (hl : ∀ c ∈ l, Fits n m c) :
    Fits n (m+l.length) (l.foldl (child u) t) := by
  induction l generalizing m t with
  | nil => exact ht
  | cons c l ih =>
    rw [List.length_cons, ← Nat.add_assoc, Nat.add_right_comm]
    exact ih (fits_combine hu ht (hl _ List.mem_cons_self))
      fun _ h => (hl _ (List.mem_cons_of_mem _ h)).mono (Nat.le_succ _)

theorem fits_arcs (hu : csize u ≤ n) (ht : Fits n m t) (hw : csize W + 2 ≤ m)
    (R : Graph) (B : List ℕ) (v : ℕ) (l : List ℕ) :
    Fits n (m+l.length) (l.foldl (arc W u R B v) t) := by
  have h (e) : (weight W e).length ≤ csize W + 2 :=
    (length_le_csize _).trans ((csize_getD_nil _ _).trans (Nat.succ_le_succ (csize_getD_nil _ _)))
  induction l generalizing m t with
  | nil => exact ht
  | cons k l ih =>
    rw [List.length_cons, ← Nat.add_assoc, Nat.add_right_comm, List.foldl_cons]
    apply ih _ (Nat.le_succ_of_le hw)
    unfold arc
    dsimp only
    cases entry R v (B.getD k v)
    · cases entry R (B.getD k v) v
      · exact ht.mono (Nat.le_succ _)
      · exact fits_introduce hu ht ((h _).trans hw) _ _
    · exact fits_introduce hu ht ((h _).trans hw) _ _

variable {M : CostModel}
private theorem fold_cost {A D : Type} [Code A] [Code D] {step : A → Rows → D → Rows}
    (hs : PTS M fun q : A × Rows × D => step q.1 q.2.1 q.2.2)
    (h : ∀ q : A × Rows × List D, ∀ k ≤ q.2.2.length,
      Fits (csize q) (2*csize q+2) ((q.2.2.take k).foldl (step q.1) q.2.1)) :
    PTS M fun q : A × Rows × List D => q.2.2.foldl (step q.1) q.2.1 :=
  pts_foldl_acc hs (((PolyIn.self.mul (PolyIn.self.add ((PolyIn.const 3).mul
    (((PolyIn.const 2).mul PolyIn.self).add (PolyIn.const 2))) |>.add (PolyIn.const 2))).add
    PolyIn.self).add (PolyIn.const 1)) fun q k hk => (h q k hk).size

theorem pts_children :
    PTS M fun q : List State × Rows × List Rows => q.2.2.foldl (child q.1) q.2.1 := by
  apply fold_cost (step := child) (pts_combine PTS.fst PTS.snd.fst' (pts_shrink PTS.snd.snd'))
  intro q k hk
  have hl := csize_snd_le q.2 |>.trans (csize_snd_le q)
  have hlen := (length_le_csize _).trans hl
  apply (fits_children (csize_fst_le q)
    (fits_input ((csize_fst_le _).trans (csize_snd_le q))) (q.2.2.take k)
    (fun _ h => fits_input ((csize_le_of_mem (List.mem_of_mem_take h)).trans hl))).mono
  rw [List.length_take]
  omega

abbrev Env := Matrix × List State × Graph × List ℕ × ℕ
def arcStepB (p : Env) := arc p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2

theorem pts_arcs :
    PTS M fun q : Env × Rows × List ℕ => q.2.2.foldl (arcStepB q.1) q.2.1 := by
  have env : PTS M fun q : Env × Rows × ℕ => q.1 := PTS.fst
  have idx : PTS M fun q : Env × Rows × ℕ => q.2.2 := PTS.snd.snd'
  have B := env.snd'.snd'.snd'.fst'
  have v := env.snd'.snd'.snd'.snd'
  have R := env.snd'.snd'.fst'
  have x := pts_getD_var 0 B idx v
  have j := (PTS.length' B).sub (PTS.const 1)
  apply fold_cost (step := arcStepB)
    (PTS.cond' (pts_entry R v x)
      (pts_introduce (PTS.getD' (PTS.getD' env.fst' v []) x []) env.snd'.fst' j idx PTS.snd.fst')
      (PTS.cond' (pts_entry R x v)
        (pts_introduce (PTS.getD' (PTS.getD' env.fst' x []) v []) env.snd'.fst' idx j PTS.snd.fst')
        PTS.snd.fst'))
  intro q k hk
  have hu := (csize_fst_le q.1.2).trans ((csize_snd_le _).trans (csize_fst_le q))
  have ht := fits_input ((csize_fst_le q.2).trans (csize_snd_le q))
  have hw := (csize_fst_le q.1).trans (csize_fst_le q)
  have hl := (length_le_csize _).trans ((csize_snd_le q.2).trans (csize_snd_le q))
  apply (fits_arcs hu (ht.mono (Nat.le_add_right _ 2)) (Nat.add_le_add_right hw 2)
    q.1.2.2.1 q.1.2.2.2.1 q.1.2.2.2.2 (q.2.2.take k)).mono
  rw [List.length_take]
  omega

theorem pts_node {A : Type} [Code A] {w : A → Matrix} {U : A → List (List State)}
    {R : A → Graph} {a : A → List ℕ} {v : A → ℕ} {l : A → List Rows}
    (hw : PTS M w) (hu : PTS M U) (hr : PTS M R) (ha : PTS M a) (hv : PTS M v)
    (hl : PTS M l) : PTS M fun x =>
      node (weight (w x)) (fun i => (U x).getD i []) (entry (R x)) (v x) (a x) (l x) := by
  have u := PTS.getD' hu ((PTS.length' ha).add (PTS.const 1)) []
  have t := (u.pair ((pts_start u).pair hl)).comp pts_children
  have b := PTS.append' ha (PTS.cons' hv (PTS.const []))
  exact ((hw.pair (u.pair (hr.pair (b.pair hv)))).pair
    (t.pair (PTS.range' ((PTS.length' b).sub (PTS.const 1))))).comp pts_arcs

end HasseJump.Binary
