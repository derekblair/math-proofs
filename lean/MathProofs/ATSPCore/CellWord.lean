import MathProofs.ATSPCore.CellScalar
import MathProofs.ATSPCore.CellCounter

/-! The midpoint evaluator `evaluate` on cells: the cell layout and the programs, with their
code size and storage. Depth `j` owns a frame: its letter mask, one-hot rows for its two
endpoints, its result block, the left result, the subset row, two unary counts, the pending
and current midpoints and two flags. The table of packed prices, the unit registers and a
few scratch cells are shared. Depth `j+1` runs through every subset of its mask with a
binary counter, keeps the subsets of half the size, and for each of them runs through the
midpoints with a one-hot cursor. The two calls of depth `j` occur in the code, so the code
doubles per depth, while the storage grows linearly. The runs are in `CellWordSim` and
`CellWordEval`. -/

namespace ATSPCore.Cells
open Finset Circuit

variable {A α : Type}

/-! ### Selection by one-hot rows -/

/-- `acc := ⋁ₓ (a x ∧ d x)` over `l`. -/
def orPairs (acc : A) (l : List α) (a d : α → A) (t : A) : Cmd A :=
  .seq (put false acc)
    (each l fun x => .seq (.gate (· && ·) (a x) (d x) t) (.gate (· || ·) acc t acc))

@[simp] lemma size_orPairs (acc : A) (l : List α) (a d : α → A) (t : A) :
    (orPairs acc l a d t).size = 4*l.length + 3 := by
  simp only [orPairs,put,Cmd.size,size_each_pair]
  omega

lemma uses_orPairs {Q : A → Prop} {acc t : A} {l : List α} {a d : α → A} (hacc : Q acc)
    (ht : Q t) (ha : ∀ x, Q (a x)) (hd : ∀ x, Q (d x)) : (orPairs acc l a d t).Uses Q :=
  ⟨⟨hacc,hacc,hacc⟩,uses_each.mpr fun x _ => ⟨⟨ha x,hd x,ht⟩,⟨hacc,ht,hacc⟩⟩⟩

lemma any_pick [DecidableEq α] {l : List α} {x : α} (hx : x ∈ l) (f : α → Bool) :
    (l.any fun q => decide (q = x) && f q) = f x := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨q,_,rfl,h⟩
    exact h
  intro h
  exact ⟨x,hx,rfl,h⟩

section Runs
variable [DecidableEq A]

/-- The pairwise selection takes one pass over the row. -/
theorem orPairs_run {acc t : A} (l : List α) {a d : α → A} (hat : acc ≠ t)
    (ha : ∀ x, a x ≠ acc ∧ a x ≠ t) (hd : ∀ x, d x ≠ acc ∧ d x ≠ t) (s : Store A) :
    ∃ s', Runs (orPairs acc l a d t) s s' (2*l.length+1) ∧
      s' acc = l.any (fun x => s (a x) && s (d x)) ∧ ∀ z, z ≠ acc → z ≠ t → s' z = s z := by
  suffices key : ∀ s : Store A, ∃ s', Runs (each l fun x => .seq (.gate (· && ·) (a x) (d x) t)
      (.gate (· || ·) acc t acc)) s s' (2*l.length) ∧
      s' acc = (s acc || l.any fun x => s (a x) && s (d x)) ∧
      ∀ z, z ≠ acc → z ≠ t → s' z = s z by
    let s₀ := Function.update s acc false
    obtain ⟨s',r,v,k⟩ := key s₀
    have same (z : A) (hz : z ≠ acc) : s₀ z = s z := Function.update_of_ne hz ..
    refine ⟨s',((run_put false acc s).seq r).cast (by omega),?_,
      fun z h₁ h₂ => by rw [k z h₁ h₂,same z h₁]⟩
    rw [v,show s₀ acc = false from Function.update_self ..,Bool.false_or]
    exact any_eq_of fun x _ => by rw [same _ (ha x).1,same _ (hd x).1]
  intro s
  induction l generalizing s with
  | nil => exact ⟨s,.nop s,by simp,fun _ _ _ => rfl⟩
  | cons x l ih =>
    let s₁ := Function.update s t (s (a x) && s (d x))
    let s₂ := Function.update s₁ acc (s₁ acc || s₁ t)
    have e₁ : s₂ acc = (s acc || (s (a x) && s (d x))) := by
      simp only [s₂,s₁,Function.update_self,Function.update_of_ne hat]
    have same (z : A) (h₁ : z ≠ acc) (h₂ : z ≠ t) : s₂ z = s z := by
      simp only [s₂,s₁]
      rw [Function.update_of_ne h₁,Function.update_of_ne h₂]
    obtain ⟨s',r',v',k'⟩ := ih s₂
    refine ⟨s',(((Runs.gate _ (a x) (d x) t s).seq (Runs.gate _ acc t acc s₁)).seq r').cast
      (by simp only [List.length_cons]; omega),?_,fun z h₁ h₂ => by rw [k' z h₁ h₂,same z h₁ h₂]⟩
    rw [v',e₁,List.any_cons,any_eq_of fun y _ => by
      rw [same _ (ha y).1 (ha y).2,same _ (hd y).1 (hd y).2],Bool.or_assoc]

/-- Commands that each set their own target from cells that none of them writes. -/
theorem each_set {l : List α} (f : α → Cmd A) (tgt : α → A) (val : α → Bool) {k : ℕ}
    (Src Scr : A → Prop) (nd : (l.map tgt).Nodup)
    (src_ok : ∀ z, Src z → ¬ Scr z ∧ ∀ x ∈ l, z ≠ tgt x) (tgt_ok : ∀ x ∈ l, ¬ Scr (tgt x))
    (s₀ : Store A)
    (step : ∀ x ∈ l, ∀ s : Store A, (∀ z, Src z → s z = s₀ z) →
      ∃ s' u, Runs (f x) s s' u ∧ u ≤ k ∧ s' (tgt x) = val x ∧
        ∀ z, z ≠ tgt x → ¬ Scr z → s' z = s z) :
    ∀ s : Store A, (∀ z, Src z → s z = s₀ z) →
      ∃ s' u, Runs (each l f) s s' u ∧ u ≤ l.length * k ∧ (∀ x ∈ l, s' (tgt x) = val x) ∧
        ∀ z, (∀ x ∈ l, z ≠ tgt x) → ¬ Scr z → s' z = s z := by
  induction l with
  | nil => exact fun s _ => ⟨s,0,.nop s,by simp,by simp,fun _ _ _ => rfl⟩
  | cons x l ih =>
    intro s hs
    rw [List.map_cons,List.nodup_cons] at nd
    obtain ⟨s₁,u₁,r₁,b₁,v₁,k₁⟩ := step x (List.mem_cons_self ..) s hs
    have hs₁ (z : A) (hz : Src z) : s₁ z = s₀ z := by
      rw [k₁ z ((src_ok z hz).2 x (List.mem_cons_self ..)) (src_ok z hz).1,hs z hz]
    obtain ⟨s',u',r',b',v',k'⟩ := ih nd.2 (fun z hz => ⟨(src_ok z hz).1,fun y hy =>
      (src_ok z hz).2 y (List.mem_cons_of_mem _ hy)⟩)
      (fun y hy => tgt_ok y (List.mem_cons_of_mem _ hy))
      (fun y hy => step y (List.mem_cons_of_mem _ hy)) s₁ hs₁
    refine ⟨s',u₁+u',r₁.seq r',?_,fun y hy => ?_,fun z hz hn => ?_⟩
    · have e : (l.length+1)*k = l.length*k + k := by ring
      rw [List.length_cons,e]
      omega
    · rcases List.mem_cons.mp hy with rfl|hy
      · rw [k' _ (fun z hz e => nd.1 (List.mem_map.mpr ⟨z,hz,e.symm⟩))
          (tgt_ok y (List.mem_cons_self ..)),v₁]
      exact v' y hy
    rw [k' z (fun y hy => hz y (List.mem_cons_of_mem _ hy)) hn,
      k₁ z (hz x (List.mem_cons_self ..)) hn]

/-- Copy a row of cells. -/
theorem copy_row {l : List α} (nd : l.Nodup) (a d : α → A) (dinj : ∀ x y, d x = d y → x = y)
    (da : ∀ x y, d x ≠ a y) (s : Store A) :
    ∃ s', Runs (each l fun x => copy (a x) (d x)) s s' l.length ∧
      (∀ x ∈ l, s' (d x) = s (a x)) ∧ ∀ z, (∀ x, d x ≠ z) → s' z = s z := by
  obtain ⟨s',r,v,k⟩ := each_gates l (fun _ p _ => p) a a d nd
    (fun x _ y _ ne => ⟨fun e => ne (dinj _ _ e),da x y,da x y⟩) s
  exact ⟨s',r,v,fun z hz => k z fun x _ => hz x⟩

/-- Combine two rows of cells into a third, position by position. -/
theorem gate_row {l : List α} (nd : l.Nodup) (f : Bool → Bool → Bool) (a a' d : α → A)
    (dinj : ∀ x y, d x = d y → x = y) (da : ∀ x y, x ≠ y → d x ≠ a y)
    (da' : ∀ x y, x ≠ y → d x ≠ a' y) (s : Store A) :
    ∃ s', Runs (each l fun x => .gate f (a x) (a' x) (d x)) s s' l.length ∧
      (∀ x ∈ l, s' (d x) = f (s (a x)) (s (a' x))) ∧ ∀ z, (∀ x, d x ≠ z) → s' z = s z := by
  obtain ⟨s',r,v,k⟩ := each_gates l (fun _ => f) a a' d nd
    (fun x _ y _ ne => ⟨fun e => ne (dinj _ _ e),da x y ne,da' x y ne⟩) s
  exact ⟨s',r,v,fun z hz => k z fun x _ => hz x⟩

/-- Set a row of cells to a constant. -/
theorem put_row {l : List α} (nd : l.Nodup) (v : Bool) (d : α → A)
    (dinj : ∀ x y, d x = d y → x = y) (s : Store A) :
    ∃ s', Runs (each l fun x => put v (d x)) s s' l.length ∧
      (∀ x ∈ l, s' (d x) = v) ∧ ∀ z, (∀ x, d x ≠ z) → s' z = s z := by
  obtain ⟨s',r,val,k⟩ := each_gates l (fun _ _ _ => v) d d d nd
    (fun x _ y _ ne => have h : d x ≠ d y := fun e => ne (dinj _ _ e); ⟨h,h,h⟩) s
  exact ⟨s',r,val,fun z hz => k z fun x _ => hz x⟩

end Runs

/-! ### Cells and programs -/

/-- The cells of the evaluator. -/
inductive WordCell (V Q : Type) (b : ℕ)
  | zero
  | table (x : Q) (v : V) (y : Q) (l : Circuit.Lane b)
  | reg (t : ℕ)
  | op (l : Circuit.Lane b)
  | tmp (l : Circuit.Lane b)
  | row (y : Q) (l : Circuit.Lane b)
  | any
  | same
  | carry
  | t
  | u
  | ok
  | seen
  | mask (j : ℕ) (v : V)
  | src (j : ℕ) (x : Q)
  | dst (j : ℕ) (y : Q)
  | res (j : ℕ) (l : Circuit.Lane b)
  | first (j : ℕ) (l : Circuit.Lane b)
  | sub (j : ℕ) (v : V)
  | wait (j : ℕ) (z : Q)
  | cur (j : ℕ) (z : Q)
  | size (j : ℕ) (i : ℕ)
  | below (j : ℕ) (i : ℕ)
  | more (j : ℕ)
  | go (j : ℕ)
  deriving DecidableEq

variable {V Q : Type} {b : ℕ}

section Program
variable [Fintype V] [Fintype Q] (ov : Emit.Order V) (oq : Emit.Order Q) (c : Arithmetic b) (n : ℕ)

/-- Select `T x v y` with the one-hot endpoint rows of depth 0: the column block of every
`y` first, then the entry. -/
def fetchCmd (v : V) : Cmd (WordCell V Q b) :=
  .seq (each (oq.items ×ˢ lanes b) fun p =>
      orPairs (.row p.1 p.2) oq.items (.src 0) (fun x => .table x v p.1 p.2) .t)
    (each (lanes b) fun l => orPairs (.op l) oq.items (.dst 0) (fun y => .row y l) .t)

/-- `res j := min (res j, x)` through the scratch block `out`. -/
def minCmd (j : ℕ) (x out : Circuit.Lane b → WordCell V Q b) : Cmd (WordCell V Q b) :=
  .seq (unitCmd .zero .reg c.least (.res j) x out) (copyScalar out (.res j))

/-- Depth 0: the empty word, then the minimum over the letters of the mask. -/
def leafCmd : Cmd (WordCell V Q b) :=
  .seq (orInto .any ov.items (.mask 0))
  (.seq (orPairs .same oq.items (.src 0) (.dst 0) .t)
  (.seq (clearScalar (.res 0))
  (.seq (.gate (fun a e => !a && e) .any .same (.res 0 none))
    (each ov.items fun v => .test (.mask 0 v) (.seq (fetchCmd oq v) (minCmd c 0 .op .tmp)) .nop))))

/-- Mark the first pending midpoint of depth `j` in its cursor. -/
def firstCmd (j : ℕ) : Cmd (WordCell V Q b) :=
  .seq (put false .seen) (each oq.items fun z =>
    .seq (.gate (fun p q => p && !q) (.wait j z) .seen (.cur j z))
      (.gate (· || ·) .seen (.wait j z) .seen))

/-- Arguments of the left call: the subset, from the start to the midpoint. -/
def leftCmd (j : ℕ) : Cmd (WordCell V Q b) :=
  .seq (each ov.items fun v => copy (.sub (j+1) v) (.mask j v))
  (.seq (each oq.items fun q => copy (.src (j+1) q) (.src j q))
    (each oq.items fun q => copy (.cur (j+1) q) (.dst j q)))

/-- Arguments of the right call: the rest of the mask, from the midpoint to the end. -/
def rightCmd (j : ℕ) : Cmd (WordCell V Q b) :=
  .seq (each ov.items fun v => .gate (fun p q => p && !q) (.mask (j+1) v) (.sub (j+1) v) (.mask j v))
  (.seq (each oq.items fun q => copy (.cur (j+1) q) (.src j q))
    (each oq.items fun q => copy (.dst (j+1) q) (.dst j q)))

/-- One midpoint: both calls, their sum, the running minimum, and the next cursor. -/
def midStep (j : ℕ) (child : Cmd (WordCell V Q b)) : Cmd (WordCell V Q b) :=
  .seq (firstCmd oq (j+1))
  (.seq (leftCmd ov oq j)
  (.seq child
  (.seq (copyScalar (.res j) (.first (j+1)))
  (.seq (rightCmd ov oq j)
  (.seq child
  (.seq (unitCmd .zero .reg c.plus (.first (j+1)) (.res j) .tmp)
  (.seq (minCmd c (j+1) .tmp .op)
  (.seq (each oq.items fun z =>
      .gate (fun p q => p && !q) (.wait (j+1) z) (.cur (j+1) z) (.wait (j+1) z))
    (orInto (.go (j+1)) oq.items (.wait (j+1)))))))))))

/-- All midpoints of one subset. -/
def midLoop (j : ℕ) (child : Cmd (WordCell V Q b)) : Cmd (WordCell V Q b) :=
  .seq (each oq.items fun z => put true (.wait (j+1) z))
  (.seq (orInto (.go (j+1)) oq.items (.wait (j+1)))
    (.loop oq.items.length (.go (j+1)) (midStep ov oq c j child)))

/-- One subset: test its size, run the midpoints if it is half of the mask, add one. -/
def subsetStep (j : ℕ) (child : Cmd (WordCell V Q b)) : Cmd (WordCell V Q b) :=
  .seq (countCmd (.below (j+1)) .t n ov.items (.sub (j+1)))
  (.seq (halfCmd .ok .t (.below (j+1)) (.size (j+1)) n)
  (.seq (.test .ok (midLoop ov oq c j child) .nop)
  (.seq (tickCmd (.mask (j+1)) (.sub (j+1)) .carry .t .u ov.items)
    (.gate (fun p _ => !p) .carry .carry (.more (j+1))))))

/-- Depth `j+1`: count the mask, start at the empty subset and run through all subsets. -/
def nodeCmd (j : ℕ) (child : Cmd (WordCell V Q b)) : Cmd (WordCell V Q b) :=
  .seq (clearScalar (.res (j+1)))
  (.seq (countCmd (.size (j+1)) .t (2*n) ov.items (.mask (j+1)))
  (.seq (each ov.items fun v => put false (.sub (j+1) v))
  (.seq (put true (.more (j+1)))
    (.loop (2^n) (.more (j+1)) (subsetStep ov oq c n j child)))))

/-- The evaluator of depth `j`. -/
def evalCmd : ℕ → Cmd (WordCell V Q b)
  | 0 => leafCmd ov oq c
  | j+1 => nodeCmd ov oq c n j (evalCmd j)

end Program

/-- Cells that the evaluator of depth `j` may change. -/
def Low (j : ℕ) : WordCell V Q b → Prop
  | .zero | .table .. => False
  | .reg _ | .op _ | .tmp _ | .row .. | .any | .same | .carry | .t | .u | .ok | .seen => True
  | .mask i _ | .src i _ | .dst i _ => i < j
  | .res i _ | .first i _ | .sub i _ | .wait i _ | .cur i _ | .size i _ | .below i _
  | .more i | .go i => i ≤ j

lemma low_succ {j : ℕ} {z : WordCell V Q b} (h : Low j z) : Low (j+1) z := by
  cases z <;> simp_all [Low] <;> omega

/-! ### Code size -/

section Size
variable [Fintype V] [Fintype Q] (ov : Emit.Order V) (oq : Emit.Order Q) (c : Arithmetic b) (n : ℕ)

omit [Fintype V] in
lemma size_fetch (v : V) : (fetchCmd oq v : Cmd (WordCell V Q b)).size ≤
    (oq.items.length+1)*(b+2)*(4*oq.items.length+4) + 3 := by
  have e₁ := size_each (oq.items ×ˢ lanes b) (fun p => orPairs (WordCell.row p.1 p.2 :
    WordCell V Q b) oq.items (.src 0) (fun x => .table x v p.1 p.2) .t)
    (k := 4*oq.items.length+3) fun _ _ => by simp
  have e₂ := size_each (lanes b) (fun l => orPairs (WordCell.op l : WordCell V Q b) oq.items
    (.dst 0) (fun y => .row y l) .t) (k := 4*oq.items.length+3) fun _ _ => by simp
  rw [List.length_product,lanes_length] at e₁
  rw [lanes_length] at e₂
  simp only [fetchCmd,Cmd.size]
  nlinarith

/-- The size of depth 0. -/
def leafSize (Nv Nq b : ℕ) := 2*Nv + 4*Nq + 2*(b+2) + 14 +
  Nv*((Nq+1)*(b+2)*(4*Nq+4) + 2*scalarGates b + 4*(b+2) + 13)

lemma size_leaf : (leafCmd ov oq c : Cmd (WordCell V Q b)).size ≤
    leafSize ov.items.length oq.items.length b := by
  have := c.minSize
  have e := size_each ov.items (fun v => Cmd.test (WordCell.mask 0 v : WordCell V Q b)
    (.seq (fetchCmd oq v) (minCmd c 0 .op .tmp)) .nop)
    (k := (oq.items.length+1)*(b+2)*(4*oq.items.length+4) + 2*scalarGates b + 4*(b+2) + 12)
    fun v _ => by
      have := size_fetch oq (b := b) (V := V) v
      simp only [minCmd,Cmd.size,size_unit,size_copyScalar]
      omega
  simp only [leafCmd,orInto,put,Cmd.size,size_orPairs,size_clearScalar,size_each_gate]
  unfold leafSize
  nlinarith

/-- The size of one midpoint besides its two calls. -/
def midSize (Nv Nq b : ℕ) := 4*Nv + 16*Nq + 8*(b+2) + 4*scalarGates b + 35

lemma size_midStep (j : ℕ) (child : Cmd (WordCell V Q b)) :
    (midStep ov oq c j child).size ≤ 2*child.size + midSize ov.items.length oq.items.length b := by
  have := c.addSize
  have := c.minSize
  simp only [midStep,firstCmd,leftCmd,rightCmd,minCmd,orInto,copy,put,Cmd.size,size_copyScalar,
    size_unit,size_each_gate,size_each_pair]
  unfold midSize
  omega

/-- The size of depth `j+1` besides its two copies of depth `j`. -/
def nodeSize (Nv Nq b n : ℕ) := 2*(b+2) + 10*n + Nv*(12*n+4) + 10*Nv + 4*Nq + 40 +
  midSize Nv Nq b

lemma size_node (j : ℕ) (child : Cmd (WordCell V Q b)) :
    (nodeCmd ov oq c n j child).size ≤
      2*child.size + nodeSize ov.items.length oq.items.length b n := by
  have m := size_midStep ov oq c j child
  have c₁ := size_count (WordCell.below (j+1)) (.t : WordCell V Q b) n ov.items (WordCell.sub (j+1))
  have c₂ := size_count (WordCell.size (j+1)) (.t : WordCell V Q b) (2*n) ov.items
    (WordCell.mask (j+1))
  have h₁ := size_half (.ok : WordCell V Q b) .t (WordCell.below (j+1)) (WordCell.size (j+1)) n
  have t₁ := size_tick (WordCell.mask (j+1)) (WordCell.sub (j+1)) (.carry : WordCell V Q b) .t .u
    ov.items
  simp only [nodeCmd,subsetStep,midLoop,orInto,put,Cmd.size,size_clearScalar,size_each_gate]
  unfold nodeSize
  nlinarith

/-- The code of depth `j` has at most `2^j` times polynomial size: each depth holds two copies
of the next. -/
theorem size_eval (j : ℕ) : (evalCmd ov oq c n j).size +
    nodeSize ov.items.length oq.items.length b n ≤
      2^j * (leafSize ov.items.length oq.items.length b +
        nodeSize ov.items.length oq.items.length b n) := by
  induction j with
  | zero =>
    have := size_leaf ov oq c
    simp only [evalCmd,pow_zero,one_mul]
    omega
  | succ j ih =>
    have := size_node ov oq c n j (evalCmd ov oq c n j)
    rw [evalCmd,pow_succ,Nat.mul_comm (2^j) 2,Nat.mul_assoc]
    omega

end Size

/-! ### Storage -/

/-- Cells that the evaluator of depth at most `k` may mention, with `R` registers and unary
counters for `n` letters. -/
def WordRoom (k R n : ℕ) : WordCell V Q b → Prop
  | .zero | .table .. | .op _ | .tmp _ | .row .. | .any | .same | .carry | .t | .u | .ok | .seen =>
    True
  | .reg t => t < R
  | .mask j _ | .src j _ | .dst j _ | .res j _ | .first j _ | .sub j _ | .wait j _ | .cur j _
  | .more j | .go j => j ≤ k
  | .size j i => j ≤ k ∧ i < 2*n
  | .below j i => j ≤ k ∧ i < n

section Storage
variable [Fintype V] [Fintype Q] (ov : Emit.Order V) (oq : Emit.Order Q) (c : Arithmetic b) (n : ℕ)
variable {k R : ℕ}

omit [Fintype V] in
lemma uses_fetch (v : V) : (fetchCmd oq v : Cmd (WordCell V Q b)).Uses (WordRoom k R n) :=
  ⟨uses_each.mpr fun _ _ => uses_orPairs trivial trivial (fun _ => Nat.zero_le k) fun _ => trivial,
    uses_each.mpr fun _ _ => uses_orPairs trivial trivial (fun _ => Nat.zero_le k) fun _ => trivial⟩

omit [Fintype V] [Fintype Q] in
lemma uses_min {j : ℕ} (hj : j ≤ k) (hR : c.least.ops.length ≤ R)
    {x out : Circuit.Lane b → WordCell V Q b} (hx : ∀ l, WordRoom k R n (x l))
    (ho : ∀ l, WordRoom k R n (out l)) : (minCmd c j x out).Uses (WordRoom k R n) :=
  ⟨uses_unit trivial (fun t ht => show t < R by omega) (fun _ => hj) hx ho,
    uses_copyScalar ho fun _ => hj⟩

lemma uses_leaf (hR : c.least.ops.length ≤ R) :
    (leafCmd ov oq c : Cmd (WordCell V Q b)).Uses (WordRoom k R n) :=
  ⟨⟨⟨trivial,trivial,trivial⟩,uses_each.mpr fun _ _ => ⟨trivial,Nat.zero_le k,trivial⟩⟩,
    uses_orPairs trivial trivial (fun _ => Nat.zero_le k) (fun _ => Nat.zero_le k),
    uses_clearScalar fun _ => Nat.zero_le k,⟨trivial,trivial,Nat.zero_le k⟩,
    uses_each.mpr fun v _ => ⟨Nat.zero_le k,⟨uses_fetch oq n v,
      uses_min c n (Nat.zero_le k) hR (fun _ => trivial) fun _ => trivial⟩,trivial⟩⟩

lemma uses_node {j : ℕ} (hj : j+1 ≤ k) (hR : scalarGates b ≤ R) {child : Cmd (WordCell V Q b)}
    (hc : child.Uses (WordRoom k R n)) : (nodeCmd ov oq c n j child).Uses (WordRoom k R n) := by
  have j₀ : j ≤ k := by omega
  have add := c.addSize
  have least := c.minSize
  have first : (firstCmd oq (j+1) : Cmd (WordCell V Q b)).Uses (WordRoom k R n) :=
    ⟨⟨trivial,trivial,trivial⟩,uses_each.mpr fun _ _ => ⟨⟨hj,trivial,hj⟩,⟨trivial,hj,trivial⟩⟩⟩
  have left : (leftCmd ov oq j : Cmd (WordCell V Q b)).Uses (WordRoom k R n) :=
    ⟨uses_each.mpr fun _ _ => ⟨hj,hj,j₀⟩,uses_each.mpr fun _ _ => ⟨hj,hj,j₀⟩,
      uses_each.mpr fun _ _ => ⟨hj,hj,j₀⟩⟩
  have right : (rightCmd ov oq j : Cmd (WordCell V Q b)).Uses (WordRoom k R n) :=
    ⟨uses_each.mpr fun _ _ => ⟨hj,hj,j₀⟩,uses_each.mpr fun _ _ => ⟨hj,hj,j₀⟩,
      uses_each.mpr fun _ _ => ⟨hj,hj,j₀⟩⟩
  have step : (midStep ov oq c j child).Uses (WordRoom k R n) :=
    ⟨first,left,hc,uses_copyScalar (fun _ => j₀) (fun _ => hj),right,hc,
      uses_unit trivial (fun t ht => show t < R by omega) (fun _ => hj) (fun _ => j₀)
        (fun _ => trivial),
      uses_min c n hj (by omega) (fun _ => trivial) (fun _ => trivial),
      uses_each.mpr fun _ _ => ⟨hj,hj,hj⟩,⟨hj,hj,hj⟩,uses_each.mpr fun _ _ => ⟨hj,hj,hj⟩⟩
  have mid : (midLoop ov oq c j child).Uses (WordRoom k R n) :=
    ⟨uses_each.mpr fun _ _ => ⟨hj,hj,hj⟩,⟨⟨hj,hj,hj⟩,uses_each.mpr fun _ _ => ⟨hj,hj,hj⟩⟩,hj,step⟩
  have pass : (subsetStep ov oq c n j child).Uses (WordRoom k R n) :=
    ⟨uses_count (fun i hi => ⟨hj,hi⟩) trivial (fun _ => hj),
      uses_half trivial trivial (fun i hi => ⟨hj,hi⟩) (fun i hi => ⟨hj,hi⟩),
      ⟨trivial,mid,trivial⟩,uses_tick (fun _ => hj) (fun _ => hj) trivial trivial trivial,
      trivial,trivial,hj⟩
  exact ⟨uses_clearScalar fun _ => hj,uses_count (fun i hi => ⟨hj,hi⟩) trivial (fun _ => hj),
    uses_each.mpr fun _ _ => ⟨hj,hj,hj⟩,⟨hj,hj,hj⟩,hj,pass⟩

/-- The evaluator of depth `j ≤ k` stays in the room of depth `k`. -/
theorem uses_eval (hR : scalarGates b ≤ R) :
    ∀ j ≤ k, (evalCmd ov oq c n j : Cmd (WordCell V Q b)).Uses (WordRoom k R n)
  | 0, _ => uses_leaf ov oq c n (c.minSize.trans hR)
  | j+1, hj => uses_node ov oq c n hj hR (uses_eval hR j (by omega))

/-- The work cells up to depth `k`: all cells besides the price table. -/
def wordList (k R : ℕ) : List (WordCell V Q b) :=
  [.zero,.any,.same,.carry,.t,.u,.ok,.seen] ++ (List.range R).map .reg ++ (lanes b).map .op ++
    (lanes b).map .tmp ++ (oq.items ×ˢ lanes b).map (fun p => .row p.1 p.2) ++
    (List.range (k+1)).flatMap fun j => ov.items.map (.mask j) ++ oq.items.map (.src j) ++
      oq.items.map (.dst j) ++ (lanes b).map (.res j) ++ (lanes b).map (.first j) ++
      ov.items.map (.sub j) ++ oq.items.map (.wait j) ++ oq.items.map (.cur j) ++
      [.more j,.go j] ++ (List.range (2*n)).map (.size j) ++ (List.range n).map (.below j)

lemma length_wordList : (wordList ov oq n k R : List (WordCell V Q b)).length = 8 + R + 2*(b+2) +
    oq.items.length*(b+2) + (k+1)*(2*ov.items.length + 4*oq.items.length + 2*(b+2) + 2 + 3*n) := by
  simp [wordList,List.length_flatMap,List.length_product]
  ring

lemma mem_wordList {z : WordCell V Q b} (h : WordRoom k R n z)
    (hz : ∀ x v y l, z ≠ .table x v y l) : z ∈ wordList ov oq n k R := by
  cases z <;> simp_all [wordList,WordRoom,ov.full,oq.full,mem_lanes]
  exact hz _ _ _ _ rfl rfl rfl rfl

/-- The work cells of depth `j` with the given number of registers. -/
def wordCells (Nv Nq b n j : ℕ) :=
  8 + scalarGates b + 2*(b+2) + Nq*(b+2) + (j+1)*(2*Nv + 4*Nq + 2*(b+2) + 2 + 3*n)

/-- Besides the price table, the evaluator of depth `j` mentions polynomially many cells. -/
theorem eval_room [DecidableEq V] [DecidableEq Q] (j : ℕ) :
    ((evalCmd ov oq c n j : Cmd (WordCell V Q b)).cells.filter
      fun z => ∀ x v y l, z ≠ .table x v y l).card ≤
      wordCells ov.items.length oq.items.length b n j := by
  have uses := uses_eval ov oq c n (k := j) (R := scalarGates b) le_rfl j le_rfl
  calc _ ≤ (wordList ov oq n j (scalarGates b)).toFinset.card :=
        card_le_card fun z hz => List.mem_toFinset.mpr
          (mem_wordList ov oq n (uses.cells z (mem_filter.mp hz).1) (mem_filter.mp hz).2)
    _ ≤ (wordList ov oq n j (scalarGates b)).length := List.toFinset_card_le _
    _ = _ := by rw [length_wordList]; rfl

end Storage

end ATSPCore.Cells
