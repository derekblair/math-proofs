import HasseCoreOracle
import HasseMetered

/-! The greedy cover on stacks. The evaluator takes both endpoints of a
Hasse edge when neither is taken yet, folding over the edges from the
last in lexicographic order. Countdown loops over two labels visit the
pairs in exactly that order. A list of counts, one per label, records
the taken labels; a pair is a Hasse edge when the table relates its
labels and a third countdown finds no label between them. The core list
is read off the counts in increasing label order.

`taken_counts` identifies the labels with a positive count with the
evaluator's selection, and `coverFlow_runs` runs the whole cover on
stacks: it leaves the core label numbers on `core` and restores every
other stack, within a bound polynomial in the number of labels. -/
namespace HasseCounting.Stack.Cover
open HasseVertexCoverFPT Odometer

/-! ### The scan on a list of counts -/

/-- The number of labels strictly between `i` and `j` in the table. -/
def between (I : Input) (i j : ℕ) : ℕ :=
  (List.range I.n).countP fun v => tableAt I i v && tableAt I v j

/-- The table has a Hasse edge from label `i` to label `j`. -/
def isEdge (I : Input) (i j : ℕ) : Bool := tableAt I i j && between I i j == 0

/-- Take both labels when neither is taken. -/
def markPair (cs : List ℕ) (i j : ℕ) : List ℕ :=
  if cs.getD i 0 = 0 ∧ cs.getD j 0 = 0 then bump (bump cs i) j else cs

/-- Visit one pair of labels. -/
def scanPair (I : Input) (cs : List ℕ) (p : ℕ × ℕ) : List ℕ :=
  if isEdge I p.1 p.2 then markPair cs p.1 p.2 else cs

/-- The pairs of labels below `n` in decreasing lexicographic order. -/
def pairsDown (n : ℕ) : List (ℕ × ℕ) :=
  (List.range n).reverse.flatMap fun i => (List.range n).reverse.map fun j => (i,j)

/-- The counts after visiting every pair. -/
def counts (I : Input) : List ℕ := (pairsDown I.n).foldl (scanPair I) (List.replicate I.n 0)

/-- The labels with a positive count. -/
def taken {n : ℕ} (cs : List ℕ) : Finset (Fin n) := Finset.univ.filter fun v => cs.getD v 0 ≠ 0

theorem getD_bump (L : List ℕ) (t v : ℕ) :
    (bump L t).getD v 0 = L.getD v 0 + if t = v ∧ t < L.length then 1 else 0 := by
  by_cases hv : v < L.length
  · rw [List.getD_eq_getElem _ _ (by rwa [length_bump]),List.getD_eq_getElem _ _ hv,getElem_bump]
    by_cases e : t = v
    · simp [e,hv]
    · simp [e]
  · rw [List.getD_eq_default _ _ (by rw [length_bump]; omega),List.getD_eq_default _ _ (by omega)]
    have : ¬(t = v ∧ t < L.length) := fun h => hv (h.1 ▸ h.2)
    simp [this]

theorem length_markPair (cs : List ℕ) (i j : ℕ) : (markPair cs i j).length = cs.length := by
  unfold markPair
  split <;> simp [length_bump]

theorem length_scanPair (I : Input) (cs : List ℕ) (p : ℕ × ℕ) :
    (scanPair I cs p).length = cs.length := by
  unfold scanPair
  split
  · exact length_markPair ..
  · rfl

theorem taken_markPair {n : ℕ} (cs : List ℕ) (hc : cs.length = n) (i j : Fin n) :
    taken (n := n) (markPair cs i j) = addPair (i,j) (taken cs) := by
  unfold markPair addPair
  by_cases h : cs.getD i 0 = 0 ∧ cs.getD j 0 = 0
  · have g : ¬((i,j).1 ∈ taken (n := n) cs ∨ (i,j).2 ∈ taken (n := n) cs) := by
      simp only [taken,Finset.mem_filter,Finset.mem_univ,true_and,not_or,not_not]
      exact h
    rw [ite_eq_left h,ite_eq_right g]
    ext v
    simp only [taken,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert]
    rw [getD_bump,getD_bump,length_bump,hc]
    simp only [i.isLt,j.isLt,and_true,Fin.val_inj]
    by_cases a : i = v <;> by_cases b : j = v <;> simp [a,b,eq_comm]
  · have g : (i,j).1 ∈ taken (n := n) cs ∨ (i,j).2 ∈ taken (n := n) cs := by
      simp only [taken,Finset.mem_filter,Finset.mem_univ,true_and]
      omega
    rw [ite_eq_right h,ite_eq_left g]

/-- The edge test of the evaluator's edge list. -/
theorem isEdge_eq (I : Input) (i j : Fin I.n) :
    isEdge I i j = (I.ltTable i j &&
      !(List.finRange I.n).any fun v => I.ltTable i v && I.ltTable v j) := by
  have t : tableAt I i j = I.ltTable i j := by simp [tableAt,i.isLt,j.isLt]
  have e : (between I i j == 0) =
      !(List.finRange I.n).any fun v => I.ltTable i v && I.ltTable v j := by
    cases hany : (List.finRange I.n).any (fun v => I.ltTable i v && I.ltTable v j)
    · rw [List.any_eq_false] at hany
      have : between I i j = 0 := by
        rw [between,List.countP_eq_zero]
        intro v hv hq
        have hv' := List.mem_range.mp hv
        exact hany ⟨v,hv'⟩ (List.mem_finRange _) (by simpa [tableAt,i.isLt,j.isLt,hv'] using hq)
      simp [this]
    · rw [List.any_eq_true] at hany
      obtain ⟨v,_,hv⟩ := hany
      have : between I i j ≠ 0 := by
        rw [between,Ne,List.countP_eq_zero]
        intro h
        exact h v (List.mem_range.mpr v.isLt) (by simpa [tableAt,i.isLt,j.isLt,v.isLt] using hv)
      simp [this]
  rw [isEdge,t,e]

theorem pairsDown_eq (n : ℕ) :
    pairsDown n = ((List.finRange n).product (List.finRange n)).reverse.map
      fun p => (p.1.val,p.2.val) := by
  rw [List.product,List.reverse_flatMap,List.map_flatMap,pairsDown,
    ← List.map_coe_finRange_eq_range,← List.map_reverse,List.flatMap_map]
  congr 1
  funext i
  simp only [Function.comp,List.map_reverse,List.map_map]
  rfl

theorem taken_foldl (I : Input) (ps : List (Fin I.n × Fin I.n)) (cs : List ℕ)
    (hc : cs.length = I.n) :
    taken (n := I.n) ((ps.map fun p => (p.1.val,p.2.val)).foldl (scanPair I) cs) =
      ps.foldl (fun s p => if (I.ltTable p.1 p.2 &&
        !(List.finRange I.n).any fun v => I.ltTable p.1 v && I.ltTable v p.2) then addPair p s
        else s) (taken cs) := by
  induction ps generalizing cs with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons,List.foldl_cons]
    rw [ih _ (by rw [length_scanPair,hc])]
    congr 1
    unfold scanPair
    simp only
    rw [isEdge_eq I p.1 p.2]
    split
    · exact taken_markPair cs hc p.1 p.2
    · rfl

/-- The counts take exactly the evaluator's greedy selection. -/
theorem taken_counts (I : Input) : taken (n := I.n) (counts I) = selected I := by
  have h0 : taken (n := I.n) (List.replicate I.n 0) = ∅ := by
    ext v
    simp [taken]
  rw [counts,pairsDown_eq,taken_foldl I _ _ (by simp),h0,List.foldl_reverse,selected,scanEdges,
    edgeList,List.foldr_filter]

theorem length_counts (I : Input) : (counts I).length = I.n := by
  have : ∀ (l : List (ℕ × ℕ)) (cs : List ℕ), (l.foldl (scanPair I) cs).length = cs.length := by
    intro l
    induction l with
    | nil => intro cs; rfl
    | cons p l ih => intro cs; rw [List.foldl_cons,ih,length_scanPair]
  rw [counts,this,List.length_replicate]

/-- The core label numbers are the labels with a positive count, in increasing order. -/
theorem ids_core (I : Input) :
    ids (Exec.core I) = (List.range I.n).filter fun v => (counts I).getD v 0 != 0 := by
  have e : ∀ x : Fin I.n, decide (x ∈ selected I) = ((counts I).getD x 0 != 0) := by
    intro x
    rw [← taken_counts,Bool.eq_iff_iff]
    simp [taken]
  rw [ids,Exec.core,List.map_map,← List.map_coe_finRange_eq_range,List.filter_map]
  simp only [Function.comp_def,e]
  rfl

theorem sum_markPair_le {cs : List ℕ} {i j : ℕ} (hi : i < cs.length) (hj : j < cs.length) :
    (markPair cs i j).sum ≤ cs.sum + 2 := by
  unfold markPair
  split
  · rw [sum_bump (by rwa [length_bump]),sum_bump hi]
  · omega

theorem sum_scanPair_le (I : Input) {cs : List ℕ} {i j : ℕ} (hi : i < cs.length)
    (hj : j < cs.length) : (scanPair I cs (i,j)).sum ≤ cs.sum + 2 := by
  unfold scanPair
  split
  · exact sum_markPair_le hi hj
  · omega

/-- The counts after the pairs whose first label is `i`. -/
def rowFold (I : Input) (i : ℕ) (cs : List ℕ) : List ℕ :=
  ((List.range I.n).reverse.map fun j => (i,j)).foldl (scanPair I) cs

theorem length_foldl_scanPair (I : Input) (l : List (ℕ × ℕ)) (cs : List ℕ) :
    (l.foldl (scanPair I) cs).length = cs.length := by
  induction l generalizing cs with
  | nil => rfl
  | cons p l ih => rw [List.foldl_cons,ih,length_scanPair]

theorem sum_foldl_scanPair (I : Input) (i : ℕ) (l : List ℕ) (cs : List ℕ)
    (hi : i < cs.length) (hl : ∀ j ∈ l, j < cs.length) :
    ((l.map fun j => (i,j)).foldl (scanPair I) cs).sum ≤ cs.sum + 2*l.length := by
  induction l generalizing cs with
  | nil => simp
  | cons j l ih =>
    simp only [List.map_cons,List.foldl_cons,List.length_cons]
    have h1 := sum_scanPair_le I hi (hl j (by simp))
    have h2 := ih (scanPair I cs (i,j)) (by rwa [length_scanPair])
      (fun x hx => by rw [length_scanPair]; exact hl x (by simp [hx]))
    omega

theorem sum_rowFold (I : Input) {i : ℕ} (cs : List ℕ) (hc : cs.length = I.n) (hi : i < I.n) :
    (rowFold I i cs).sum ≤ cs.sum + 2*I.n := by
  have := sum_foldl_scanPair I i (List.range I.n).reverse cs (by omega)
    (fun j hj => by
      have := List.mem_range.mp (List.mem_reverse.mp hj)
      omega)
  simpa [rowFold] using this

theorem foldl_rowFold (I : Input) (l : List ℕ) (hl : ∀ i ∈ l, i < I.n) (cs : List ℕ)
    (hc : cs.length = I.n) :
    (l.foldl (fun c i => rowFold I i c) cs).length = I.n ∧
      (l.foldl (fun c i => rowFold I i c) cs).sum ≤ cs.sum + 2*I.n*l.length := by
  induction l generalizing cs with
  | nil => simp [hc]
  | cons i l ih =>
    simp only [List.foldl_cons,List.length_cons]
    have hi := hl i (by simp)
    have h1 := sum_rowFold I cs hc hi
    have hlen : (rowFold I i cs).length = I.n := by rw [rowFold,length_foldl_scanPair,hc]
    obtain ⟨h2,h3⟩ := ih (fun x hx => hl x (by simp [hx])) _ hlen
    refine ⟨h2,?_⟩
    rw [Nat.mul_add,Nat.mul_one]
    omega

theorem counts_eq (I : Input) :
    counts I = (List.range I.n).reverse.foldl (fun c i => rowFold I i c) (List.replicate I.n 0) := by
  rw [counts,pairsDown,List.foldl_flatMap]
  rfl

theorem sum_counts_le (I : Input) : (counts I).sum ≤ 2*I.n*I.n := by
  have := (foldl_rowFold I (List.range I.n).reverse
    (fun i hi => List.mem_range.mp (List.mem_reverse.mp hi)) (List.replicate I.n 0) (by simp)).2
  rw [← counts_eq] at this
  simpa using this

/-- A countdown from `n` visits `n - 1 - k` at step `k`. -/
theorem take_down_succ (n k : ℕ) (hk : k < n) :
    (List.range n).reverse.take (k+1) = (List.range n).reverse.take k ++ [n-1-k] := by
  rw [List.take_add_one,List.getElem?_eq_getElem (by simpa using hk)]
  simp [List.getElem_reverse]

/-! ### Tests on stacks -/

variable {K : Type} [DecidableEq K]

local notation:max s "[" k " ↦ " v "]" => Function.update s k v

/-- Ask an oracle and run `p` when it answers true. The answer bit is consumed. -/
theorem oracle_guard {Q p : Flow K} {X Y R : K} {rel : ℕ → ℕ → Bool} {Ok : Store K → Prop}
    {dm cq cp a : ℕ} {price : ℕ → ℕ → ℕ} (hQ : ExactOracle Q X Y R rel Ok dm price)
    {s t : Store K} {x y : ℕ} (hx : x < dm) (hy : y < dm) (le : price x y ≤ cq)
    (hOk : Ok s) (hX : s X = unary x) (hY : s Y = unary y) (hR : s R = [])
    (hp : rel x y = true → Metered p s t a cp) (hn : rel x y = false → t = s) :
    Metered (.seq Q (guard R p)) s t (price x y + ((if rel x y then a else 0) + 1))
      (cq + (cp + 1)) := by
  have q := hQ s x y hx hy hOk hX hY
  rw [hR] at q
  have e : ∀ b : Bool, (s[R ↦ [b]])[R ↦ []] = s := fun b => by
    rw [Function.update_idem,← hR,Function.update_eq_self]
  cases h : rel x y with
  | true =>
    rw [h] at q
    have g : execute (popCode R) (s[R ↦ [true]]) = (some true,s) := by
      rw [← e true]
      simp [popCode,execute]
    rw [ite_eq_left rfl]
    exact ⟨q.seq (Runs.yes g (hp h).run), Nat.add_le_add le (Nat.add_le_add_right (hp h).bound 1)⟩
  | false =>
    rw [h] at q
    have g : execute (popCode R) (s[R ↦ [false]]) = (some false,s) := by
      rw [← e false]
      simp [popCode,execute]
    rw [hn h, ite_eq_right Bool.false_ne_true]
    exact ⟨q.seq (Runs.no g Runs.nop), Nat.add_le_add le (Nat.add_le_add_right (Nat.zero_le cp) 1)⟩

/-- Only the selected branch contributes to the exact clock. -/
theorem empty_test {A : K} {p q : Flow K} {s t : Store K} {a b d cp cq : ℕ} (hA : s A = unary a)
    (hp : a = 0 → Metered p s t b cp) (hq : a ≠ 0 → Metered q s t d cq) :
    Metered (.test (emptyCode A) p q) s t ((if a = 0 then b else d) + 1) (cp + cq + 1) := by
  by_cases h : a = 0
  · have g : execute (emptyCode A) s = (some true,s) := by simp [emptyCode,execute,hA,h]
    rw [ite_eq_left h]
    exact ⟨.yes g (hp h).run, by have := (hp h).bound; omega⟩
  · obtain ⟨i,rfl⟩ : ∃ i, a = i + 1 := ⟨a - 1,by omega⟩
    have g : execute (emptyCode A) s = (some false,s) := by
      have e : s[A ↦ true :: unary i] = s := by
        rw [← unary_succ,← hA,Function.update_eq_self]
      rw [unary_succ] at hA
      simp [emptyCode,execute,hA,e]
    rw [ite_eq_right h]
    exact ⟨.no g (hq h).run, by have := (hq h).bound; omega⟩

/-! ### Stacks of the cover -/

/-- Names of the cover stacks. -/
inductive Reg
  | width | table | counts | counts' | iC | jC | vC | flag | bit | row | col | scratch
  | temp | temp' | out | index' | num | num' | core
  deriving DecidableEq

/-- Scratch stacks of the cover, empty between steps. -/
def scratch : List Reg := [.counts',.bit,.row,.col,.scratch,.temp,.temp',.out,.index',.num,.num']

section Flows

variable (r : Reg → K)

/-- Push the table entry of the labels on `X` and `Y` onto `bit`. -/
def query (X Y : Reg) : Flow K :=
  ask (r X) (r Y) (r .row) (r .width) (r .col) (r .scratch) (r .table) (r .temp') (r .bit)

/-- The input is in place and the scratch stacks are empty. -/
structure Ready (I : Input) (s : Store K) : Prop where
  width : s (r .width) = unary I.n
  table : s (r .table) = comparisonBits I
  empty : ∀ x ∈ scratch, s (r x) = []

theorem Ready.update {r : Reg → K} (hr : Function.Injective r) {I : Input} {s : Store K}
    (hs : Ready r I s) {x : Reg} (hx : x ∈ [Reg.counts,.iC,.jC,.vC,.flag,.core]) (v : List Bool) :
    Ready r I (s[r x ↦ v]) := by
  have hne : ∀ y ∈ [Reg.width,.table] ++ scratch, r y ≠ r x := by
    intro y hy e
    rw [hr e] at hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [scratch] at hy
  refine ⟨?_,?_,fun y hy => ?_⟩
  · rw [Function.update_of_ne (hne _ (by simp))]; exact hs.width
  · rw [Function.update_of_ne (hne _ (by simp))]; exact hs.table
  · rw [Function.update_of_ne (hne _ (by simp [hy]))]; exact hs.empty y hy

omit [DecidableEq K] in
theorem Ready.tready {r : Reg → K} {I : Input} {s : Store K} (hs : Ready r I s) :
    Holds (tableReady (r .row) (r .width) (r .col) (r .scratch) (r .table) (r .temp') I) s := by
  intro e he
  simp only [tableReady,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  · exact hs.empty .row (by decide)
  · exact hs.width
  · exact hs.empty .col (by decide)
  · exact hs.empty .scratch (by decide)
  · exact hs.table
  · exact hs.empty .temp' (by decide)

theorem query_oracle (hr : Function.Injective r) {X Y : Reg}
    (h : [X,Y,.row,.width,.col,.scratch,.table,.temp',.bit].Nodup) (I : Input) :
    ExactOracle (query r X Y) (r X) (r Y) (r .bit) (tableAt I)
      (Holds (tableReady (r .row) (r .width) (r .col) (r .scratch) (r .table) (r .temp') I))
      I.n (askTicks I.n) :=
  askOracle_exact (h.map hr) I

/-- One label `v` of the inner countdown: count it on `flag` when it lies
between the labels on `iC` and `jC`. -/
def interStep : Flow K :=
  .seq (query r .iC .vC) (guard (r .bit) (.seq (query r .vC .jC) (guard (r .bit) (put (r .flag) true))))

def interStepTicks (I : Input) (i j v : ℕ) :=
  askTicks I.n i v + ((if tableAt I i v then askTicks I.n v j +
    ((if tableAt I v j then 1 else 0) + 1) else 0) + 1)

theorem interStep_runs (hr : Function.Injective r) {I : Input} {s : Store K} (hs : Ready r I s)
    {i j v f : ℕ} (hi : i < I.n) (hj : j < I.n) (hv : v < I.n)
    (hI : s (r .iC) = unary i) (hJ : s (r .jC) = unary j) (hV : s (r .vC) = unary v)
    (hF : s (r .flag) = unary f) :
    Metered (interStep r) s
      (s[r .flag ↦ unary (f + if tableAt I i v && tableAt I v j then 1 else 0)])
      (interStepTicks I i j v) (2*(5*I.n*I.n+7*I.n+9) + 3) := by
  have hR := hs.empty .bit (by decide)
  have same : s[r .flag ↦ unary f] = s := by rw [← hF,Function.update_eq_self]
  refine (oracle_guard (cp := (5*I.n*I.n+7*I.n+9) + (1+1))
    (a := askTicks I.n v j + ((if tableAt I v j then 1 else 0) + 1))
    (query_oracle r hr (X := .iC) (Y := .vC) (by decide) I) hi hv (askTicks_le I hi hv)
    hs.tready hI hV hR
    (fun h1 => oracle_guard (cp := 1) (a := 1)
      (query_oracle r hr (X := .vC) (Y := .jC) (by decide) I) hv hj (askTicks_le I hv hj)
      hs.tready hV hJ hR (fun h2 => ?_) (fun h2 => ?_)) (fun h1 => ?_)).congr rfl rfl (by omega)
  · refine Metered.fixed ((put_runs (r .flag) true s).congr ?_ rfl)
    simp [h1,h2,hF,unary_succ]
  · simp [h1,h2,same]
  · simp [h1,same]

/-- Count on `flag` the labels between the labels on `iC` and `jC`. -/
def interFlow : Flow K :=
  .seq (copyAll (r .width) (r .vC) (r .temp)) (.loop (popCode (r .vC)) (interStep r))

/-- A bound on the inner countdown for `n` labels. -/
def interCost (n : ℕ) : ℕ := (2*n+2) + (n*((2*(5*n*n+7*n+9) + 3)+1)+1)

def interTicks (I : Input) (i j : ℕ) :=
  (2*I.n+2) + ((∑ k ∈ Finset.range I.n, (interStepTicks I i j (I.n - k - 1) + 1)) + 1)

theorem interFlow_runs (hr : Function.Injective r) {I : Input} {s : Store K} (hs : Ready r I s)
    {i j : ℕ} (hi : i < I.n) (hj : j < I.n) (hI : s (r .iC) = unary i)
    (hJ : s (r .jC) = unary j) (hV : s (r .vC) = []) (hF : s (r .flag) = []) :
    Metered (interFlow r) s (s[r .flag ↦ unary (between I i j)]) (interTicks I i j) (interCost I.n) := by
  have hr' : ∀ a b, r a = r b ↔ a = b := fun a b => hr.eq_iff
  have z_temp := hs.empty .temp (by decide)
  have c1 := copyAll_runs (X := r .width) (Y := r .vC) (T := r .temp) (by simp [hr'])
    (by simp [hr']) (by simp [hr']) (s := s) z_temp
  rw [hs.width,hV,reverse_unary,List.append_nil,length_unary] at c1
  let q : ℕ → Bool := fun v => tableAt I i v && tableAt I v j
  let cnt : ℕ → ℕ := fun k => ((List.range I.n).reverse.take k).countP q
  let P : ℕ → Store K := fun k => s[r .vC ↦ unary (I.n - k)][r .flag ↦ unary (cnt k)]
  let Q : ℕ → Store K := fun k => s[r .vC ↦ unary (I.n - k - 1)][r .flag ↦ unary (cnt k)]
  have go : ∀ k < I.n, execute (popCode (r .vC)) (P k) = (some true,Q k) := by
    intro k hk
    obtain ⟨c,hc⟩ : ∃ c, I.n - k = c + 1 := ⟨I.n - k - 1,by omega⟩
    simp only [P,Q,hc]
    simp [popCode,execute,unary_succ,hr']
    funext x
    chain_at x [r .vC,r .flag]
  have body : ∀ k < I.n, Metered (interStep r) (Q k) (P (k+1))
      (interStepTicks I i j (I.n - k - 1)) (2*(5*I.n*I.n+7*I.n+9) + 3) := by
    intro k hk
    have hQ : Ready r I (Q k) :=
      (hs.update hr (x := .vC) (by simp) _).update hr (x := .flag) (by simp) _
    have st := interStep_runs r hr hQ hi hj (v := I.n - k - 1) (f := cnt k) (by omega)
      (by simp [Q,hr',hI])
      (by simp [Q,hr',hJ]) (by simp [Q,hr']) (by simp [Q])
    refine st.congr ?_ rfl le_rfl
    have e : cnt (k+1) = cnt k + if q (I.n - k - 1) then 1 else 0 := by
      simp only [cnt]
      rw [take_down_succ _ _ hk,List.countP_append]
      have : I.n - 1 - k = I.n - k - 1 := by omega
      simp [this]
    have e' : I.n - (k+1) = I.n - k - 1 := by omega
    simp only [Q,P,e,e',q]
    funext x
    chain_at x [r .flag,r .vC]
  have stop : execute (popCode (r .vC)) (P I.n) = (some false,P I.n) := by
    simp [popCode,execute,P,hr']
  have l2 := Metered.loop_of I.n P Q (fun k => interStepTicks I i j (I.n - k - 1)) go body stop
  have s0 : P 0 = s[r .vC ↦ unary I.n] := by
    simp only [P,cnt,List.take_zero,List.countP_nil,Nat.sub_zero,unary_zero]
    funext x
    chain_at x [r .flag,r .vC]
  rw [s0] at l2
  refine ((Metered.fixed c1).seq l2).congr ?_ rfl le_rfl
  · have e : cnt I.n = between I i j := by
      simp only [cnt,between]
      rw [List.take_of_length_le (by simp),List.countP_reverse]
    simp only [P,Nat.sub_self,unary_zero,e]
    funext x
    chain_at x [r .flag,r .vC]

/-- Copy the count of the label on `X` onto `out`. -/
def readCount (X : Reg) : Flow K := nth (r .counts) (r X) (r .out) (r .counts') (r .index') (r .temp)

/-- Add one to the counts of the labels on `iC` and `jC`. -/
def bumpBoth : Flow K :=
  .seq (copyAll (r .iC) (r .num) (r .temp))
    (.seq (bumpFlow (r .counts) (r .counts') (r .num) (r .num') (r .temp))
    (.seq (copyAll (r .jC) (r .num) (r .temp))
      (bumpFlow (r .counts) (r .counts') (r .num) (r .num') (r .temp))))

/-- Take the labels on `iC` and `jC` when neither has a positive count. -/
def markFlow : Flow K :=
  .seq (readCount r .iC) (.test (emptyCode (r .out))
    (.seq (readCount r .jC) (.test (emptyCode (r .out)) (bumpBoth r) (dropAll (r .out))))
    (dropAll (r .out)))

omit [DecidableEq K] in
theorem read_regs (hr : Function.Injective r) {X : Reg} (hX : X ∈ [Reg.iC,.jC,.vC]) :
    NthRegs (r .counts) (r X) (r .out) (r .counts') (r .index') (r .temp) := by
  have hr' : ∀ a b, r a = r b ↔ a = b := fun a b => hr.eq_iff
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hX
  rcases hX with rfl | rfl | rfl <;> constructor <;> simp [hr']

/-- A bound on reading one of `n` counts whose sum is at most `S`. -/
def readCost (n S : ℕ) : ℕ := 2*(n*(2*S+3+1)+n+2) + (2*S+3)

/-- A bound on adding one to one of `n` counts whose sum is at most `S`. -/
def bumpCost (n S : ℕ) : ℕ := 2*(n*(2*S+3+1)+n+2) + n + 2

theorem readCount_runs (hr : Function.Injective r) {I : Input} {s : Store K} (hs : Ready r I s)
    (cs : List ℕ) (hc : cs.length = I.n) {S : ℕ} (hS : cs.sum ≤ S) {X : Reg}
    (hX : X ∈ [Reg.iC,.jC,.vC]) {i : ℕ} (hi : i < I.n) (hC : s (r .counts) = ulist cs)
    (hI : s (r X) = unary i) :
    Metered (readCount r X) s (s[r .out ↦ unary (cs.getD i 0)]) (nthTicks cs i) (readCost I.n S) := by
  have n1 := nth_exact (read_regs r hr hX) cs i (by omega) hC hI (hs.empty .counts' (by decide))
    (hs.empty .index' (by decide)) (hs.empty .temp (by decide))
  rw [hs.empty .out (by decide),List.append_nil,← List.getD_eq_getElem cs 0] at n1
  refine ⟨n1, ?_⟩
  have price := nthTicks_le cs i (by omega)
  have : i*(2*cs.sum+3+1) ≤ I.n*(2*S+3+1) := Nat.mul_le_mul hi.le (by omega)
  simp only [readCost]
  omega

def bumpTicks (cs : List ℕ) (i : ℕ) := 2*seekTicks cs i + i + 2

def bothTicks (cs : List ℕ) (i j : ℕ) :=
  (2*i+2) + (bumpTicks cs i + ((2*j+2) + bumpTicks (bump cs i) j))

theorem bumpBoth_runs (hr : Function.Injective r) {I : Input} {s : Store K} (hs : Ready r I s)
    (cs : List ℕ) (hc : cs.length = I.n) {S : ℕ} (hS : cs.sum + 1 ≤ S) {i j : ℕ} (hi : i < I.n)
    (hj : j < I.n) (hC : s (r .counts) = ulist cs) (hI : s (r .iC) = unary i)
    (hJ : s (r .jC) = unary j) :
    Metered (bumpBoth r) s (s[r .counts ↦ ulist (bump (bump cs i) j)])
      (bothTicks cs i j) ((2*I.n+2) + bumpCost I.n S + ((2*I.n+2) + bumpCost I.n S)) := by
  have hr' : ∀ a b, r a = r b ↔ a = b := fun a b => hr.eq_iff
  have z_temp := hs.empty .temp (by decide)
  have z_num := hs.empty .num (by decide)
  have z_num' := hs.empty .num' (by decide)
  have z_counts' := hs.empty .counts' (by decide)
  have hnd : [r .counts,r .counts',r .num,r .num',r .temp].Nodup :=
    (by decide : [Reg.counts,.counts',.num,.num',.temp].Nodup).map hr
  have c1 := copyAll_runs (X := r .iC) (Y := r .num) (T := r .temp) (by simp [hr'])
    (by simp [hr']) (by simp [hr']) (s := s) z_temp
  rw [hI,z_num,reverse_unary,List.append_nil,length_unary] at c1
  let s1 := s[r .num ↦ unary i]
  have b2 := bumpFlow_exact hnd cs i (by omega) (s := s1) (by simp [s1,hr',hC])
    (by simp [s1,hr',z_counts']) (by simp [s1]) (by simp [s1,hr',z_num'])
    (by simp [s1,hr',z_temp])
  let s2 := s1[r .counts ↦ ulist (bump cs i)][r .num ↦ []]
  have c3 := copyAll_runs (X := r .jC) (Y := r .num) (T := r .temp) (by simp [hr'])
    (by simp [hr']) (by simp [hr']) (s := s2) (by simp [s2,s1,hr',z_temp])
  have e3 : s2 (r .jC) = unary j := by simp [s2,s1,hr',hJ]
  have e3' : s2 (r .num) = [] := by simp [s2]
  rw [e3,e3',reverse_unary,List.append_nil,length_unary] at c3
  let s3 := s2[r .num ↦ unary j]
  have hl : (bump cs i).length = cs.length := length_bump ..
  have b4 := bumpFlow_exact hnd (bump cs i) j (by omega) (s := s3) (by simp [s3,s2,hr'])
    (by simp [s3,s2,s1,hr',z_counts']) (by simp [s3]) (by simp [s3,s2,s1,hr',z_num'])
    (by simp [s3,s2,s1,hr',z_temp])
  refine ⟨(c1.seq (b2.seq (c3.seq b4))).congr ?_ rfl, ?_⟩
  · clear c1 b2 c3 b4
    simp only [s3,s2,s1]
    funext x
    chain_at x [r .num,r .counts]
  · have sb : (bump cs i).sum = cs.sum + 1 := sum_bump (by omega)
    have m1 : i*(2*cs.sum+3+1) ≤ I.n*(2*S+3+1) := Nat.mul_le_mul hi.le (by omega)
    have m2 : j*(2*(bump cs i).sum+3+1) ≤ I.n*(2*S+3+1) := Nat.mul_le_mul hj.le (by omega)
    have p1 := seekTicks_le cs i
    have p2 := seekTicks_le (bump cs i) j
    simp only [bothTicks,bumpTicks,bumpCost]
    omega

/-- A bound on taking a pair of labels among `n` counts whose sum is at most `S`. -/
def markCost (n S : ℕ) : ℕ :=
  readCost n S + (readCost n S + ((2*n+2) + bumpCost n S + ((2*n+2) + bumpCost n S)) + 2*S + 2)
    + 2*S + 2

def markTicks (cs : List ℕ) (i j : ℕ) :=
  nthTicks cs i + ((if cs.getD i 0 = 0 then
    nthTicks cs j + ((if cs.getD j 0 = 0 then bothTicks cs i j else cs.getD j 0 + 1) + 1)
    else cs.getD i 0 + 1) + 1)

theorem markFlow_runs (hr : Function.Injective r) {I : Input} {s : Store K} (hs : Ready r I s)
    (cs : List ℕ) (hc : cs.length = I.n) {S : ℕ} (hS : cs.sum + 1 ≤ S) {i j : ℕ} (hi : i < I.n)
    (hj : j < I.n) (hC : s (r .counts) = ulist cs) (hI : s (r .iC) = unary i)
    (hJ : s (r .jC) = unary j) :
    Metered (markFlow r) s (s[r .counts ↦ ulist (markPair cs i j)]) (markTicks cs i j)
      (markCost I.n S) := by
  have z_out := hs.empty .out (by decide)
  have same : ∀ v, v = [] → s[r .out ↦ v] = s := fun v hv => by
    rw [hv,← z_out,Function.update_eq_self]
  have hle : ∀ x, cs.getD x 0 ≤ S := fun x => by
    rcases Nat.lt_or_ge x cs.length with h | h
    · rw [List.getD_eq_getElem _ _ h]
      have := le_sum_of_mem (List.getElem_mem h)
      omega
    · rw [List.getD_eq_default _ _ h]
      exact Nat.zero_le _
  have r1 := readCount_runs r hr hs cs hc (S := S) (by omega) (X := .iC) (by simp) hi hC hI
  have drop : ∀ x, cs.getD x 0 ≠ 0 → markPair cs i j = cs →
      Metered (dropAll (r .out)) (s[r .out ↦ unary (cs.getD x 0)])
        (s[r .counts ↦ ulist (markPair cs i j)]) (cs.getD x 0 + 1) (S + 1) := by
    intro x _ e
    refine ⟨(dropAll_eq (A := r .out) (unary (cs.getD x 0)) (by simp)).congr ?_
      (by rw [length_unary]), Nat.add_le_add_right (hle x) 1⟩
    rw [e,Function.update_idem,same _ rfl,← hC,Function.update_eq_self]
  refine (r1.seq (empty_test (a := cs.getD i 0)
    (b := nthTicks cs j + ((if cs.getD j 0 = 0 then bothTicks cs i j else cs.getD j 0 + 1) + 1))
    (cp := readCost I.n S + (((2*I.n+2) + bumpCost I.n S + ((2*I.n+2) + bumpCost I.n S)) +
      (S + 1) + 1)) (cq := S + 1) (by simp) (fun h0 => ?_)
    (fun h0 => drop i h0 (by rw [markPair,ite_eq_right (fun h => h0 h.1)])))).congr rfl rfl ?_
  · rw [h0,unary_zero,same _ rfl]
    have r2 := readCount_runs r hr hs cs hc (S := S) (by omega) (X := .jC) (by simp) hj hC hJ
    refine r2.seq (empty_test (a := cs.getD j 0) (by simp) (fun h1 => ?_)
      (fun h1 => drop j h1 (by rw [markPair,ite_eq_right (fun h => h1 h.2)])))
    rw [h1,unary_zero,same _ rfl]
    have e : markPair cs i j = bump (bump cs i) j := by rw [markPair,ite_eq_left ⟨h0,h1⟩]
    rw [e]
    exact bumpBoth_runs r hr hs cs hc hS hi hj hC hI hJ
  · simp only [markCost]
    omega

/-- Visit the pair of labels on `iC` and `jC`. -/
def pairStep : Flow K :=
  .seq (query r .iC .jC) (guard (r .bit) (.seq (interFlow r)
    (.seq (.test (emptyCode (r .flag)) (markFlow r) .nop) (dropAll (r .flag)))))

/-- A bound on visiting a pair among `n` counts whose sum is at most `S`. -/
def pairCost (n S : ℕ) : ℕ :=
  (5*n*n+7*n+9) + ((interCost n + ((markCost n S + 0 + 1) + (n + 1))) + 1)

def pairTicks (I : Input) (cs : List ℕ) (i j : ℕ) :=
  askTicks I.n i j + ((if tableAt I i j then interTicks I i j +
    (((if between I i j = 0 then markTicks cs i j else 0) + 1) + (between I i j + 1))
    else 0) + 1)

theorem pairStep_runs (hr : Function.Injective r) {I : Input} {s : Store K} (hs : Ready r I s)
    (cs : List ℕ) (hc : cs.length = I.n) {S : ℕ} (hS : cs.sum + 1 ≤ S) {i j : ℕ} (hi : i < I.n)
    (hj : j < I.n) (hC : s (r .counts) = ulist cs) (hI : s (r .iC) = unary i)
    (hJ : s (r .jC) = unary j) (hV : s (r .vC) = []) (hF : s (r .flag) = []) :
    Metered (pairStep r) s (s[r .counts ↦ ulist (scanPair I cs (i,j))]) (pairTicks I cs i j)
      (pairCost I.n S) := by
  have hr' : ∀ a b, r a = r b ↔ a = b := fun a b => hr.eq_iff
  have hR := hs.empty .bit (by decide)
  have hb : between I i j ≤ I.n := by
    unfold between
    exact List.countP_le_length.trans (by simp)
  have same : s[r .counts ↦ ulist cs] = s := by rw [← hC,Function.update_eq_self]
  refine oracle_guard (cp := interCost I.n + ((markCost I.n S + 0 + 1) + (I.n + 1)))
    (a := interTicks I i j + (((if between I i j = 0 then markTicks cs i j else 0) + 1) +
      (between I i j + 1)))
    (query_oracle r hr (X := .iC) (Y := .jC) (by decide) I) hi hj (askTicks_le I hi hj)
    hs.tready hI hJ hR (fun h1 => ?_) (fun h1 => ?_)
  · have f1 := interFlow_runs r hr hs hi hj hI hJ hV hF
    let s1 := s[r .flag ↦ unary (between I i j)]
    have hs1 : Ready r I s1 := hs.update hr (x := .flag) (by simp) _
    have t2 := empty_test (A := r .flag) (a := between I i j) (p := markFlow r) (q := .nop) (cp := markCost I.n S)
      (b := markTicks cs i j) (d := 0) (cq := 0) (s := s1) (t := s1[r .counts ↦ ulist (scanPair I cs (i,j))]) (by simp [s1])
      (fun h0 => by
        have e : scanPair I cs (i,j) = markPair cs i j := by simp [scanPair,isEdge,h1,h0]
        rw [e]
        exact markFlow_runs r hr hs1 cs hc hS hi hj (by simp [s1,hr',hC]) (by simp [s1,hr',hI])
          (by simp [s1,hr',hJ]))
      (fun h0 => by
        have e : scanPair I cs (i,j) = cs := by simp [scanPair,isEdge,h0]
        refine Metered.fixed (Runs.nop.congr ?_ rfl)
        rw [e,← Function.update_eq_self (r .counts) s1]
        simp [s1,hr',hC])
    have d3 := dropAll_eq (A := r .flag) (unary (between I i j))
      (s := s1[r .counts ↦ ulist (scanPair I cs (i,j))]) (by simp [s1,hr'])
    rw [length_unary] at d3
    refine (f1.seq (t2.seq (Metered.fixed d3))).congr ?_ rfl ?_
    · simp only [s1]
      funext x
      chain_at x [r .flag,r .counts]
    · omega
  · have e : scanPair I cs (i,j) = cs := by simp [scanPair,isEdge,h1]
    rw [e,same]

/-- Visit the pairs whose first label is on `iC`, in decreasing order of the second label. -/
def rowFlow : Flow K :=
  .seq (copyAll (r .width) (r .jC) (r .temp)) (.loop (popCode (r .jC)) (pairStep r))

/-- A bound on visiting the pairs of one first label among `n` counts whose sum
stays at most `S`. -/
def rowCost (n S : ℕ) : ℕ := (2*n+2) + (n*(pairCost n S + 1) + 1)

def rowTicks (I : Input) (i : ℕ) (cs : List ℕ) :=
  let part : ℕ → List ℕ := fun k =>
    (((List.range I.n).reverse.take k).map fun j => (i,j)).foldl (scanPair I) cs
  (2*I.n+2) + ((∑ k ∈ Finset.range I.n, (pairTicks I (part k) i (I.n - k - 1) + 1)) + 1)

theorem rowFlow_runs (hr : Function.Injective r) {I : Input} {s : Store K} (hs : Ready r I s)
    (cs : List ℕ) (hc : cs.length = I.n) {S : ℕ} (hS : cs.sum + 2*I.n + 1 ≤ S) {i : ℕ}
    (hi : i < I.n) (hC : s (r .counts) = ulist cs) (hI : s (r .iC) = unary i)
    (hJ : s (r .jC) = []) (hV : s (r .vC) = []) (hF : s (r .flag) = []) :
    Metered (rowFlow r) s (s[r .counts ↦ ulist (rowFold I i cs)]) (rowTicks I i cs) (rowCost I.n S) := by
  have hr' : ∀ a b, r a = r b ↔ a = b := fun a b => hr.eq_iff
  have z_temp := hs.empty .temp (by decide)
  have c1 := copyAll_runs (X := r .width) (Y := r .jC) (T := r .temp) (by simp [hr'])
    (by simp [hr']) (by simp [hr']) (s := s) z_temp
  rw [hs.width,hJ,reverse_unary,List.append_nil,length_unary] at c1
  let part : ℕ → List ℕ := fun k =>
    (((List.range I.n).reverse.take k).map fun j => (i,j)).foldl (scanPair I) cs
  let P : ℕ → Store K := fun k => s[r .jC ↦ unary (I.n - k)][r .counts ↦ ulist (part k)]
  let Q : ℕ → Store K := fun k => s[r .jC ↦ unary (I.n - k - 1)][r .counts ↦ ulist (part k)]
  have hlen : ∀ k, (part k).length = I.n := fun k => by
    simp only [part]
    rw [length_foldl_scanPair,hc]
  have hsum : ∀ k ≤ I.n, (part k).sum + 1 ≤ S := fun k hk => by
    have := sum_foldl_scanPair I i ((List.range I.n).reverse.take k) cs (by omega)
      (fun x hx => by
        have := List.mem_range.mp (List.mem_reverse.mp (List.mem_of_mem_take hx))
        omega)
    have hl : ((List.range I.n).reverse.take k).length ≤ I.n := by simp
    simp only [part]
    omega
  have go : ∀ k < I.n, execute (popCode (r .jC)) (P k) = (some true,Q k) := by
    intro k hk
    obtain ⟨c,hc⟩ : ∃ c, I.n - k = c + 1 := ⟨I.n - k - 1,by omega⟩
    simp only [P,Q,hc]
    simp [popCode,execute,unary_succ,hr']
    funext x
    chain_at x [r .jC,r .counts]
  have body : ∀ k < I.n, Metered (pairStep r) (Q k) (P (k+1))
      (pairTicks I (part k) i (I.n - k - 1)) (pairCost I.n S) := by
    intro k hk
    have hQ : Ready r I (Q k) :=
      (hs.update hr (x := .jC) (by simp) _).update hr (x := .counts) (by simp) _
    have st := pairStep_runs r hr hQ (part k) (hlen k) (hsum k hk.le) hi (j := I.n - k - 1)
      (by omega) (by simp [Q]) (by simp [Q,hr',hI]) (by simp [Q,hr']) (by simp [Q,hr',hV])
      (by simp [Q,hr',hF])
    refine st.congr ?_ rfl le_rfl
    have e : part (k+1) = scanPair I (part k) (i,I.n - k - 1) := by
      simp only [part]
      rw [take_down_succ _ _ hk,List.map_append,List.foldl_append]
      have : I.n - 1 - k = I.n - k - 1 := by omega
      simp [this]
    have e' : I.n - (k+1) = I.n - k - 1 := by omega
    simp only [Q,P,e,e']
    funext x
    chain_at x [r .counts,r .jC]
  have stop : execute (popCode (r .jC)) (P I.n) = (some false,P I.n) := by
    simp [popCode,execute,P,hr']
  have l2 := Metered.loop_of I.n P Q (fun k => pairTicks I (part k) i (I.n - k - 1)) go body stop
  have s0 : P 0 = s[r .jC ↦ unary I.n] := by
    simp only [P,part,List.take_zero,List.map_nil,List.foldl_nil,Nat.sub_zero]
    funext x
    chain_at x [r .counts,r .jC]
  rw [s0] at l2
  refine ((Metered.fixed c1).seq l2).congr ?_ rfl le_rfl
  · have e : part I.n = rowFold I i cs := by
      simp only [part,rowFold]
      rw [List.take_of_length_le (by simp)]
    simp only [P,Nat.sub_self,unary_zero,e]
    funext x
    chain_at x [r .counts,r .jC]

/-- Visit all pairs of labels in decreasing lexicographic order. -/
def scanFlow : Flow K :=
  .seq (copyAll (r .width) (r .iC) (r .temp)) (.loop (popCode (r .iC)) (rowFlow r))

/-- A bound on visiting all pairs of `n` labels. -/
def scanCost (n : ℕ) : ℕ := (2*n+2) + (n*(rowCost n (2*n*n+2*n+1) + 1) + 1)

def scanTicks (I : Input) :=
  let part : ℕ → List ℕ := fun k =>
    ((List.range I.n).reverse.take k).foldl (fun c i => rowFold I i c) (List.replicate I.n 0)
  (2*I.n+2) + ((∑ k ∈ Finset.range I.n, (rowTicks I (I.n - k - 1) (part k) + 1)) + 1)

theorem scanFlow_runs (hr : Function.Injective r) {I : Input} {s : Store K} (hs : Ready r I s)
    (hC : s (r .counts) = ulist (List.replicate I.n 0)) (hI : s (r .iC) = [])
    (hJ : s (r .jC) = []) (hV : s (r .vC) = []) (hF : s (r .flag) = []) :
    Metered (scanFlow r) s (s[r .counts ↦ ulist (counts I)]) (scanTicks I) (scanCost I.n) := by
  have hr' : ∀ a b, r a = r b ↔ a = b := fun a b => hr.eq_iff
  have z_temp := hs.empty .temp (by decide)
  have c1 := copyAll_runs (X := r .width) (Y := r .iC) (T := r .temp) (by simp [hr'])
    (by simp [hr']) (by simp [hr']) (s := s) z_temp
  rw [hs.width,hI,reverse_unary,List.append_nil,length_unary] at c1
  let part : ℕ → List ℕ := fun k =>
    ((List.range I.n).reverse.take k).foldl (fun c i => rowFold I i c) (List.replicate I.n 0)
  let P : ℕ → Store K := fun k => s[r .iC ↦ unary (I.n - k)][r .counts ↦ ulist (part k)]
  let Q : ℕ → Store K := fun k => s[r .iC ↦ unary (I.n - k - 1)][r .counts ↦ ulist (part k)]
  have hpart : ∀ k, (part k).length = I.n ∧ (part k).sum ≤ 2*I.n*I.n := fun k => by
    have hl : ((List.range I.n).reverse.take k).length ≤ I.n := by simp
    obtain ⟨h1,h2⟩ := foldl_rowFold I ((List.range I.n).reverse.take k)
      (fun i hi => List.mem_range.mp (List.mem_reverse.mp (List.mem_of_mem_take hi)))
      (List.replicate I.n 0) (by simp)
    refine ⟨h1,h2.trans ?_⟩
    have := Nat.mul_le_mul_left (2*I.n) hl
    simp only [List.sum_replicate,smul_eq_mul,Nat.mul_zero,Nat.zero_add]
    exact this
  have go : ∀ k < I.n, execute (popCode (r .iC)) (P k) = (some true,Q k) := by
    intro k hk
    obtain ⟨c,hc⟩ : ∃ c, I.n - k = c + 1 := ⟨I.n - k - 1,by omega⟩
    simp only [P,Q,hc]
    simp [popCode,execute,unary_succ,hr']
    funext x
    chain_at x [r .iC,r .counts]
  have body : ∀ k < I.n, Metered (rowFlow r) (Q k) (P (k+1))
      (rowTicks I (I.n - k - 1) (part k)) (rowCost I.n (2*I.n*I.n+2*I.n+1)) := by
    intro k hk
    have hQ : Ready r I (Q k) :=
      (hs.update hr (x := .iC) (by simp) _).update hr (x := .counts) (by simp) _
    have st := rowFlow_runs r hr hQ (part k) (hpart k).1 (S := 2*I.n*I.n+2*I.n+1)
      (by have := (hpart k).2; omega)
      (i := I.n - k - 1) (by omega) (by simp [Q]) (by simp [Q,hr']) (by simp [Q,hr',hJ])
      (by simp [Q,hr',hV]) (by simp [Q,hr',hF])
    refine st.congr ?_ rfl le_rfl
    have e : part (k+1) = rowFold I (I.n - k - 1) (part k) := by
      simp only [part]
      rw [take_down_succ _ _ hk,List.foldl_append]
      have : I.n - 1 - k = I.n - k - 1 := by omega
      simp [this]
    have e' : I.n - (k+1) = I.n - k - 1 := by omega
    simp only [Q,P,e,e']
    funext x
    chain_at x [r .counts,r .iC]
  have stop : execute (popCode (r .iC)) (P I.n) = (some false,P I.n) := by
    simp [popCode,execute,P,hr']
  have l2 := Metered.loop_of I.n P Q (fun k => rowTicks I (I.n - k - 1) (part k)) go body stop
  have s0 : P 0 = s[r .iC ↦ unary I.n] := by
    simp only [P,part,List.take_zero,List.foldl_nil,Nat.sub_zero]
    funext x
    chain_at x [r .counts,r .iC]
  rw [s0] at l2
  refine ((Metered.fixed c1).seq l2).congr ?_ rfl le_rfl
  · have e : part I.n = counts I := by
      simp only [part]
      rw [List.take_of_length_le (by simp),← counts_eq]
    simp only [P,Nat.sub_self,unary_zero,e]
    funext x
    chain_at x [r .counts,r .iC]

/-- Push the label on `vC` onto `core` when its count is positive. -/
def listStep : Flow K :=
  .seq (readCount r .vC) (.test (emptyCode (r .out)) .nop
    (.seq (dropAll (r .out)) (.seq (put (r .core) false) (copyAll (r .vC) (r .core) (r .temp)))))

/-- Push the labels with a positive count onto `core`, in increasing order. -/
def listFlow : Flow K :=
  .seq (copyAll (r .width) (r .vC) (r .temp)) (.loop (popCode (r .vC)) (listStep r))

/-- A bound on reading off `n` counts whose sum is at most `S`. -/
def listCost (n S : ℕ) : ℕ :=
  (2*n+2) + (n*((readCost n S + (0 + ((S+1) + (1 + (2*n+2))) + 1)) + 1) + 1)

def listStepTicks (cs : List ℕ) (v : ℕ) :=
  nthTicks cs v + ((if cs.getD v 0 = 0 then 0 else
    (cs.getD v 0 + 1) + (1 + (2*v+2))) + 1)

def listTicks (I : Input) (cs : List ℕ) :=
  (2*I.n+2) + ((∑ k ∈ Finset.range I.n, (listStepTicks cs (I.n - k - 1) + 1)) + 1)

theorem listFlow_runs (hr : Function.Injective r) {I : Input} {s : Store K} (hs : Ready r I s)
    (cs : List ℕ) (hc : cs.length = I.n) {S : ℕ} (hS : cs.sum ≤ S)
    (hC : s (r .counts) = ulist cs) (hV : s (r .vC) = []) (hK : s (r .core) = []) :
    Metered (listFlow r) s
      (s[r .core ↦ ulist ((List.range I.n).filter fun v => cs.getD v 0 != 0)])
      (listTicks I cs) (listCost I.n S) := by
  have hr' : ∀ a b, r a = r b ↔ a = b := fun a b => hr.eq_iff
  have z_temp := hs.empty .temp (by decide)
  have z_out := hs.empty .out (by decide)
  have hle : ∀ x, cs.getD x 0 ≤ S := fun x => by
    rcases Nat.lt_or_ge x cs.length with h | h
    · rw [List.getD_eq_getElem _ _ h]
      have := le_sum_of_mem (List.getElem_mem h)
      omega
    · rw [List.getD_eq_default _ _ h]
      exact Nat.zero_le _
  have c1 := copyAll_runs (X := r .width) (Y := r .vC) (T := r .temp) (by simp [hr'])
    (by simp [hr']) (by simp [hr']) (s := s) z_temp
  rw [hs.width,hV,reverse_unary,List.append_nil,length_unary] at c1
  let sel : ℕ → Bool := fun v => cs.getD v 0 != 0
  let part : ℕ → List ℕ := fun k => (List.range' (I.n - k) k).filter sel
  let P : ℕ → Store K := fun k => s[r .vC ↦ unary (I.n - k)][r .core ↦ ulist (part k)]
  let Q : ℕ → Store K := fun k => s[r .vC ↦ unary (I.n - k - 1)][r .core ↦ ulist (part k)]
  have go : ∀ k < I.n, execute (popCode (r .vC)) (P k) = (some true,Q k) := by
    intro k hk
    obtain ⟨c,hc⟩ : ∃ c, I.n - k = c + 1 := ⟨I.n - k - 1,by omega⟩
    simp only [P,Q,hc]
    simp [popCode,execute,unary_succ,hr']
    funext x
    chain_at x [r .vC,r .core]
  have body : ∀ k < I.n, Metered (listStep r) (Q k) (P (k+1))
      (listStepTicks cs (I.n - k - 1)) (readCost I.n S + (0 + ((S+1) + (1 + (2*I.n+2))) + 1)) := by
    intro k hk
    have hQ : Ready r I (Q k) :=
      (hs.update hr (x := .vC) (by simp) _).update hr (x := .core) (by simp) _
    have ep : part (k+1) = if sel (I.n - k - 1) then (I.n - k - 1) :: part k else part k := by
      simp only [part]
      have e1 : I.n - (k+1) = I.n - k - 1 := by omega
      have e2 : I.n - k - 1 + 1 = I.n - k := by omega
      rw [e1,List.range'_succ,e2,List.filter_cons]
    have e' : I.n - (k+1) = I.n - k - 1 := by omega
    have r1 := readCount_runs r hr hQ cs hc hS (X := .vC) (by simp) (i := I.n - k - 1) (by omega)
      (by simp [Q,hr',hC]) (by simp [Q,hr'])
    have same : (Q k)[r .out ↦ []] = Q k := by
      rw [← Function.update_eq_self (r .out) (Q k)]
      simp [Q,hr',z_out]
    refine r1.seq (empty_test (A := r .out) (a := cs.getD (I.n - k - 1) 0) (p := .nop)
      (b := 0) (d := (cs.getD (I.n - k - 1) 0 + 1) + (1 + (2*(I.n - k - 1)+2)))
      (cp := 0) (by simp) (fun h0 => ?_) (fun h0 => ?_))
    · rw [h0,unary_zero,same]
      have hs0 : sel (I.n - k - 1) = false := by
        rw [show sel (I.n - k - 1) = (cs.getD (I.n - k - 1) 0 != 0) from rfl,h0]
        rfl
      refine Metered.fixed (Runs.nop.congr ?_ rfl)
      simp only [P,Q,ep,hs0,e']
      rfl
    · have hs1 : sel (I.n - k - 1) = true := by
        rw [show sel (I.n - k - 1) = (cs.getD (I.n - k - 1) 0 != 0) from rfl]
        exact bne_iff_ne.mpr h0
      have d1 := dropAll_eq (A := r .out) (unary (cs.getD (I.n - k - 1) 0))
        (s := (Q k)[r .out ↦ unary (cs.getD (I.n - k - 1) 0)]) (by simp)
      rw [Function.update_idem,same] at d1
      have p2 := put_runs (r .core) false (Q k)
      have c3 := copyAll_runs (X := r .vC) (Y := r .core) (T := r .temp) (by simp [hr'])
        (by simp [hr']) (by simp [hr']) (s := (Q k)[r .core ↦ false :: Q k (r .core)])
        (by simp [Q,hr',z_temp])
      refine ⟨(d1.seq (p2.seq c3)).congr ?_ ?_, ?_⟩
      · simp only [P,Q,ep,hs1,e']
        simp [hr',reverse_unary]
      · simp [Q,hr']
      · have := hle (I.n - k - 1)
        omega
  have stop : execute (popCode (r .vC)) (P I.n) = (some false,P I.n) := by
    simp [popCode,execute,P,hr']
  have l2 := Metered.loop_of I.n P Q (fun k => listStepTicks cs (I.n - k - 1)) go body stop
  have s0 : P 0 = s[r .vC ↦ unary I.n] := by
    simp only [P,part,Nat.sub_zero,List.range'_zero,List.filter_nil,ulist_nil]
    funext x
    chain_at x [r .core,r .vC]
  rw [s0] at l2
  refine ((Metered.fixed c1).seq l2).congr ?_ rfl le_rfl
  · have e : part I.n = (List.range I.n).filter sel := by
      simp only [part,Nat.sub_self,List.range_eq_range']
    simp only [P,Nat.sub_self,unary_zero,e,sel]
    funext x
    chain_at x [r .core,r .vC]

/-- Lay down one zero count per label. -/
def initFlow : Flow K :=
  .seq (copyAll (r .width) (r .num) (r .temp))
    (.seq (times (r .num) (r .num') (put (r .counts) false)) (dropAll (r .num)))

/-- A bound on laying down `n` zero counts. -/
def initCost (n : ℕ) : ℕ := (2*n+2) + ((n*(1+1)+n+2) + (n+1))

theorem initFlow_runs (hr : Function.Injective r) {I : Input} {s : Store K} (hs : Ready r I s)
    (hC : s (r .counts) = []) :
    Runs (initFlow r) s (s[r .counts ↦ ulist (List.replicate I.n 0)]) (initCost I.n) := by
  have hr' : ∀ a b, r a = r b ↔ a = b := fun a b => hr.eq_iff
  have z_temp := hs.empty .temp (by decide)
  have z_num := hs.empty .num (by decide)
  have z_num' := hs.empty .num' (by decide)
  have c1 := copyAll_runs (X := r .width) (Y := r .num) (T := r .temp) (by simp [hr'])
    (by simp [hr']) (by simp [hr']) (s := s) z_temp
  rw [hs.width,z_num,reverse_unary,List.append_nil,length_unary] at c1
  let S : ℕ → Store K := fun j => s[r .counts ↦ List.replicate j false]
  have body : ∀ j < I.n, Runs (put (r .counts) false) (S j) (S (j+1)) 1 := by
    intro j _
    refine (put_runs (r .counts) false (S j)).congr ?_ rfl
    simp only [S,Function.update_self,Function.update_idem,List.replicate_succ]
  have av : ∀ Z, r .counts ≠ Z → (put (r .counts) false).Avoids Z := fun Z h => by
    simp [put,Flow.Avoids,Code.avoids,h]
  have t2 := times_const (I := r .num) (I' := r .num') (by simp [hr']) (av _ (by simp [hr']))
    (av _ (by simp [hr'])) I.n S 1 body
  have s0 : (S 0)[r .num ↦ unary I.n][r .num' ↦ []] = s[r .num ↦ unary I.n] := by
    simp only [S,List.replicate_zero]
    funext x
    chain_at x [r .num',r .num,r .counts]
  rw [s0] at t2
  have d3 := dropAll_eq (A := r .num) (unary I.n)
    (s := (S I.n)[r .num ↦ unary I.n][r .num' ↦ []]) (by simp [hr'])
  refine (c1.seq (t2.seq d3)).congr ?_ ?_
  · rw [ulist_replicate_zero]
    simp only [S]
    funext x
    chain_at x [r .num',r .num,r .counts]
  · simp only [initCost,length_unary]

/-- The greedy cover: leave on `core` the core label numbers in increasing order. -/
def coverFlow : Flow K :=
  .seq (initFlow r) (.seq (scanFlow r) (.seq (listFlow r) (dropAll (r .counts))))

/-- A bound on the greedy cover of `n` labels. -/
def coverCost (n : ℕ) : ℕ :=
  initCost n + (scanCost n + (listCost n (2*n*n) + (2*n*n + n + 1)))

def coverTicks (I : Input) :=
  initCost I.n + (scanTicks I + (listTicks I (counts I) + ((counts I).sum + I.n + 1)))

/-- The cover flow leaves on `core` the label numbers of the evaluator's core,
as a unary list in increasing order, and restores every other stack. -/
theorem coverFlow_metered (hr : Function.Injective r) {I : Input} {s : Store K} (hs : Ready r I s)
    (hC : s (r .counts) = []) (hI : s (r .iC) = []) (hJ : s (r .jC) = []) (hV : s (r .vC) = [])
    (hF : s (r .flag) = []) (hK : s (r .core) = []) :
    Metered (coverFlow r) s (s[r .core ↦ ulist (ids (Exec.core I))]) (coverTicks I) (coverCost I.n) := by
  have hr' : ∀ a b, r a = r b ↔ a = b := fun a b => hr.eq_iff
  have i1 := initFlow_runs r hr hs hC
  let s1 := s[r .counts ↦ ulist (List.replicate I.n 0)]
  have hs1 : Ready r I s1 := hs.update hr (x := .counts) (by simp) _
  have sc := scanFlow_runs r hr hs1 (by simp [s1]) (by simp [s1,hr',hI]) (by simp [s1,hr',hJ])
    (by simp [s1,hr',hV]) (by simp [s1,hr',hF])
  let s2 := s1[r .counts ↦ ulist (counts I)]
  have hs2 : Ready r I s2 := hs1.update hr (x := .counts) (by simp) _
  have l3 := listFlow_runs r hr hs2 (counts I) (length_counts I) (sum_counts_le I)
    (by simp [s2]) (by simp [s2,s1,hr',hV]) (by simp [s2,s1,hr',hK])
  rw [← ids_core] at l3
  have d4 := dropAll_eq (A := r .counts) (ulist (counts I))
    (s := s2[r .core ↦ ulist (ids (Exec.core I))]) (by simp [s2,hr'])
  rw [length_ulist,length_counts] at d4
  refine ((Metered.fixed i1).seq (sc.seq (l3.seq (Metered.fixed d4)))).congr ?_ rfl ?_
  · simp only [s2,s1]
    funext x
    chain_at x [r .counts,r .core]
  · have := sum_counts_le I
    simp only [coverCost]
    omega

theorem coverFlow_runs (hr : Function.Injective r) {I : Input} {s : Store K} (hs : Ready r I s)
    (hC : s (r .counts) = []) (hI : s (r .iC) = []) (hJ : s (r .jC) = []) (hV : s (r .vC) = [])
    (hF : s (r .flag) = []) (hK : s (r .core) = []) :
    RunsLE (coverFlow r) s (s[r .core ↦ ulist (ids (Exec.core I))]) (coverCost I.n) :=
  (coverFlow_metered r hr hs hC hI hJ hV hF hK).bounded

end Flows

end HasseCounting.Stack.Cover
