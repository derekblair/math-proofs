import HasseCoreOrders
import HasseMatrixAccess

/-! A comparison oracle for the core-order sweep that reads the input's
comparison table. Two indexed reads copy the label numbers of the core
entries named by `x` and `y` from a unary list. The comparison query of
`HasseMatrixAccess` runs as a routine on five stacks of the caller,
consumes the two numbers and exits with the table entry, which the flow
pushes. With the core of the input, the order sweep runs on this oracle.
The table query of two label numbers and the equality of two unary
numbers are also stated as oracles for other passes. -/
namespace HasseCounting.Stack.Odometer
open HasseVertexCoverFPT

/-- The final states of the comparison query are its exits. -/
def queryExit : Row.State → Row.State ⊕ Bool
  | .row => .inl .row
  | .across => .inl .across
  | .reset => .inl .reset
  | .scan => .inl .scan
  | .back d => .inl (.back d)
  | .clear d => .inl (.clear d)
  | .done d => .inr d

/-- The comparison query as a routine whose exit is the answer. -/
def queryRoutine : Routine (Mul.Wire Empty) Row.State Bool := routineOf Row.query queryExit

/-- Address formation, the round trip to the bit and clearing the address. -/
def queryTicks (n i j : ℕ) :=
  let a := j+n*i
  i*(2*n+3)+1+(2*a+2)+(a+1)

theorem queryRoutine_exact (s : Store Empty) (I : Input) (i j : Fin I.n) :
    Trace queryRoutine.prog (some (.inl .row))
      (Row.store s (comparisonBits I) i.val I.n j.val 0) (some (.inr (I.ltTable i j)))
      (Row.store s (comparisonBits I) 0 I.n 0 0) (queryTicks I.n i.val j.val) := by
  exact routineOf_trace (fun l => by cases l <;> simp [queryExit,Row.query]) rfl rfl
    (Row.query_trace s I i j).1

theorem queryTicks_le (I : Input) (i j : Fin I.n) :
    queryTicks I.n i.val j.val ≤ 5*I.n*I.n+3*I.n+4 :=
  (Row.query_trace (fun k : Empty => k.elim) I i j).2

theorem queryRoutine_trace (s : Store Empty) (I : Input) (i j : Fin I.n) :
    ∃ c ≤ 5*I.n*I.n+3*I.n+4, Trace queryRoutine.prog (some (.inl .row))
      (Row.store s (comparisonBits I) i.val I.n j.val 0) (some (.inr (I.ltTable i j)))
      (Row.store s (comparisonBits I) 0 I.n 0 0) c := by
  exact ⟨_,queryTicks_le I i j,queryRoutine_exact s I i j⟩

variable {K : Type} [DecidableEq K]

local notation:max s "[" k " ↦ " v "]" => Function.update s k v

/-- The stacks of the comparison query among the caller's stacks. -/
def wireAt (Rf Wd Ra Rs Tb : K) : Mul.Wire Empty → K
  | .factor => Rf
  | .operand => Wd
  | .acc => Ra
  | .saved => Rs
  | .result => Tb
  | .other k => k.elim

/-- Distinct target stacks make `wireAt` a renaming. -/
def wireRename {Rf Wd Ra Rs Tb : K} (h : [Rf,Wd,Ra,Rs,Tb].Nodup) :
    Rename (Mul.Wire Empty) K where
  map := wireAt Rf Wd Ra Rs Tb
  inv k := if k = Rf then some .factor else if k = Wd then some .operand else
    if k = Ra then some .acc else if k = Rs then some .saved else
    if k = Tb then some .result else none
  inv_map w := by
    nodup_ne h
    rcases w with _ | _ | _ | _ | _ | k <;> first | exact k.elim | simp [wireAt, *]
  map_inv := by
    intro k' w e
    split_ifs at e <;> cases e <;> simp_all [wireAt]

theorem embed_query {Rf Wd Ra Rs Tb : K} (h : [Rf,Wd,Ra,Rs,Tb].Nodup) (S : Store K)
    (s : Store Empty) (t : List Bool) (i n j : ℕ) (hf : S Rf = unary i) (hw : S Wd = unary n)
    (ha : S Ra = unary j) (hs : S Rs = []) (ht : S Tb = t) :
    (wireRename h).embed S (Row.store s t i n j 0) = S := by
  nodup_ne h
  funext k
  simp only [Rename.embed,wireRename]
  split_ifs <;> simp_all [Row.store,Mul.mem,Row.unary,unary]

theorem embed_query_done {Rf Wd Ra Rs Tb : K} (h : [Rf,Wd,Ra,Rs,Tb].Nodup) (S : Store K)
    (s : Store Empty) (t : List Bool) (n : ℕ) (hw : S Wd = unary n) (hs : S Rs = [])
    (ht : S Tb = t) :
    (wireRename h).embed S (Row.store s t 0 n 0 0) = S[Rf ↦ []][Ra ↦ []] := by
  nodup_ne h
  funext k
  simp only [Rename.embed,wireRename,Function.update_apply]
  split_ifs <;> simp_all [Row.store,Mul.mem,Row.unary,unary]

/-- Compare in the table the labels whose numbers are on the row stack `Rf` and
the column stack `Ra`, clear both and push the answer on `R`. -/
def askTable (Rf Wd Ra Rs Tb R : K) : Flow K :=
  .call (queryRoutine.onto (wireAt Rf Wd Ra Rs Tb)) .row fun d => put R d

theorem askTable_exact {Rf Wd Ra Rs Tb R : K} (h : [Rf,Wd,Ra,Rs,Tb,R].Nodup) {I : Input}
    (i j : Fin I.n) {s : Store K} (hf : s Rf = unary i.val) (hw : s Wd = unary I.n)
    (ha : s Ra = unary j.val) (hs : s Rs = []) (ht : s Tb = comparisonBits I) :
    Runs (askTable Rf Wd Ra Rs Tb R) s (s[Rf ↦ []][Ra ↦ []][R ↦ I.ltTable i j :: s R])
      (queryTicks I.n i.val j.val + 1) := by
  have h' := h
  nodup_ne h'
  have hn : [Rf,Wd,Ra,Rs,Tb].Nodup := by nodup_intro
  have tr := queryRoutine_exact (fun k => k.elim) I i j
  have tr' := Routine.onto_trace (wireRename hn) queryRoutine s tr
  rw [embed_query hn s _ _ _ I.n _ hf hw ha hs ht,embed_query_done hn s _ _ I.n hw hs ht] at tr'
  refine (Runs.call (k := fun d => put R d) tr' (put_runs R _ _)).congr ?_ rfl
  simp [*]

theorem askTable_runs {Rf Wd Ra Rs Tb R : K} (h : [Rf,Wd,Ra,Rs,Tb,R].Nodup) {I : Input}
    (i j : Fin I.n) {s : Store K} (hf : s Rf = unary i.val) (hw : s Wd = unary I.n)
    (ha : s Ra = unary j.val) (hs : s Rs = []) (ht : s Tb = comparisonBits I) :
    RunsLE (askTable Rf Wd Ra Rs Tb R) s (s[Rf ↦ []][Ra ↦ []][R ↦ I.ltTable i j :: s R])
      (5*I.n*I.n+3*I.n+5) := by
  exact (askTable_exact h i j hf hw ha hs ht).le (Nat.add_le_add_right (queryTicks_le I i j) 1)

/-- Read the label numbers of the core entries named on `X` and `Y`, compare
them in the table and push the answer on `R`. -/
def coreOracle (C X Y C' I' T Rf Wd Ra Rs Tb R : K) : Flow K :=
  .seq (nth C X Rf C' I' T) (.seq (nth C Y Ra C' I' T) (askTable Rf Wd Ra Rs Tb R))

/-- The oracle's own stacks hold the label numbers `l`, the width and the
table, and its scratch stacks are empty. -/
def OracleOk (C C' I' T Rf Wd Ra Rs Tb : K) (l : List ℕ) (I : Input) (s : Store K) : Prop :=
  s C = ulist l ∧ s C' = [] ∧ s I' = [] ∧ s T = [] ∧ s Rf = [] ∧ s Wd = unary I.n ∧
    s Ra = [] ∧ s Rs = [] ∧ s Tb = comparisonBits I

/-- Writes to stacks that the oracle does not own keep its invariant. -/
theorem oracleOk_steady {C C' I' T Rf Wd Ra Rs Tb : K} {l : List ℕ} {I : Input}
    {regs : List K} (h : ∀ A ∈ regs, A ∉ [C,C',I',T,Rf,Wd,Ra,Rs,Tb]) :
    Steady regs (OracleOk C C' I' T Rf Wd Ra Rs Tb l I) := by
  intro s A v hA hs
  have hA' := h A hA
  simp only [List.mem_cons,List.not_mem_nil,not_or,or_false] at hA'
  obtain ⟨_,_,_,_,_,_,_,_,_⟩ := hA'
  add_symm_ne
  obtain ⟨_,_,_,_,_,_,_,_,_⟩ := hs
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> rw [Function.update_of_ne (by assumption)] <;>
    assumption

/-- The label numbers of a list of vertices. -/
def ids {I : Input} (cs : List (Vertex I)) : List ℕ := cs.map fun v => v.id.val

theorem lessAt_vertex {I : Input} (cs : List (Vertex I)) {x y : ℕ} (hx : x < cs.length)
    (hy : y < cs.length) : lessAt cs x y = I.ltTable cs[x].id cs[y].id := by
  rw [lessAt,List.getElem?_eq_getElem hx,List.getElem?_eq_getElem hy]
  exact Bool.decide_eq_true

/-- Both seeks traverse just the entries preceding the digit. -/
def nthTicks (l : List ℕ) (i : ℕ) := 2*seekTicks l i + (2*l.getD i 0+3)

theorem nthTicks_le (l : List ℕ) (i : ℕ) (hi : i < l.length) :
    nthTicks l i ≤ 2*(i*(2*l.sum+3+1)+i+2) + (2*l.sum+3) := by
  rw [nthTicks,List.getD_eq_getElem _ _ hi]
  have seek := seekTicks_le l i
  have cell := le_sum_of_mem (List.getElem_mem hi)
  omega

def coreTicks (n : ℕ) (l : List ℕ) (x y : ℕ) :=
  nthTicks l x + (nthTicks l y + (queryTicks n (l.getD x 0) (l.getD y 0) + 1))

/-- The oracle answers `lessAt cs` for all entries below the length of `cs`. -/
theorem coreOracle_exact {C X Y C' I' T Rf Wd Ra Rs Tb R : K}
    (h : [C,X,Y,C',I',T,Rf,Wd,Ra,Rs,Tb,R].Nodup) {I : Input} (cs : List (Vertex I)) :
    ExactOracle (coreOracle C X Y C' I' T Rf Wd Ra Rs Tb R) X Y R (lessAt cs)
      (OracleOk C C' I' T Rf Wd Ra Rs Tb (ids cs) I) cs.length
      (coreTicks I.n (ids cs)) := by
  have h' := h
  nodup_ne h'
  intro s x y hx hy ⟨hC,hC',hI',hT,hRf,hWd,hRa,hRs,hTb⟩ hX hY
  have hl : (ids cs).length = cs.length := List.length_map _
  -- the label number of entry `x`
  have g1 : NthRegs C X Rf C' I' T := by constructor <;> assumption
  have r1 := nth_exact g1 (ids cs) x (by rw [hl]; exact hx) hC hX hC' hI' hT
  rw [hRf,List.append_nil] at r1
  let s1 := s[Rf ↦ unary (ids cs)[x]]
  -- the label number of entry `y`
  have g2 : NthRegs C Y Ra C' I' T := by constructor <;> assumption
  have r2 := nth_exact g2 (ids cs) y (by rw [hl]; exact hy) (s := s1) (by simp [s1, *])
    (by simp [s1, *]) (by simp [s1, *]) (by simp [s1, *]) (by simp [s1, *])
  rw [show s1 Ra = [] by simp [s1, *],List.append_nil] at r2
  let s2 := s1[Ra ↦ unary (ids cs)[y]]
  -- the table entry
  have hn : [Rf,Wd,Ra,Rs,Tb,R].Nodup := by nodup_intro
  have r3 := askTable_exact hn cs[x].id cs[y].id (s := s2) (by simp [s2,s1,ids, *])
    (by simp [s2,s1, *]) (by simp [s2,s1,ids, *]) (by simp [s2,s1, *]) (by simp [s2,s1, *])
  rw [← lessAt_vertex cs hx hy] at r3
  refine (r1.seq (r2.seq r3)).congr ?_ ?_
  · funext k
    simp only [s2,s1,Function.update_apply]
    split_ifs <;> simp_all
  · rw [coreTicks,nthTicks,nthTicks,List.getD_eq_getElem _ _ (show x < (ids cs).length by omega),
      List.getD_eq_getElem _ _ (show y < (ids cs).length by omega)]
    simp only [ids,List.getElem_map]

theorem coreOracle_spec {C X Y C' I' T Rf Wd Ra Rs Tb R : K}
    (h : [C,X,Y,C',I',T,Rf,Wd,Ra,Rs,Tb,R].Nodup) {I : Input} (cs : List (Vertex I)) :
    Oracle (coreOracle C X Y C' I' T Rf Wd Ra Rs Tb R) X Y R (lessAt cs)
      (OracleOk C C' I' T Rf Wd Ra Rs Tb (ids cs) I) cs.length
      (2*(2*(cs.length*(2*(ids cs).sum+3+1)+cs.length+2)+(2*(ids cs).sum+3)) +
        (5*I.n*I.n+3*I.n+4) + 1) := by
  intro s x y hx hy ok hX hY
  refine (coreOracle_exact h cs s x y hx hy ok hX hY).le ?_
  have hl : (ids cs).length = cs.length := List.length_map _
  have bx := nthTicks_le (ids cs) x (by omega)
  have by' := nthTicks_le (ids cs) y (by omega)
  have q := queryTicks_le I cs[x].id cs[y].id
  have ex : (ids cs).getD x 0 = cs[x].id.val := by
    rw [List.getD_eq_getElem _ _ (show x < (ids cs).length by omega)]
    simp [ids]
  have ey : (ids cs).getD y 0 = cs[y].id.val := by
    rw [List.getD_eq_getElem _ _ (show y < (ids cs).length by omega)]
    simp [ids]
  rw [coreTicks,ex,ey]
  have e1 := Nat.mul_le_mul_right (2*(ids cs).sum+3+1) hx.le
  have e2 := Nat.mul_le_mul_right (2*(ids cs).sum+3+1) hy.le
  omega

/-- The order sweep over the index tuples of the input's core, on the table
oracle. The stacks that the sweep writes must avoid the oracle's own stacks. -/
theorem coreSweep_runs {D E B T F P P' X Y X' Y' R Bad C C' I' T' Rf Wd Ra Rs Tb : K}
    (hs : [D,E,B,T,F,P,P',X,Y,X',Y',R,Bad].Nodup) (hq : [C,X,Y,C',I',T',Rf,Wd,Ra,Rs,Tb,R].Nodup)
    (hd : ∀ A ∈ [D,P,P',X,Y,T,X',Y',R,Bad], A ∉ [C,C',I',T',Rf,Wd,Ra,Rs,Tb]) (I : Input)
    {p : Flow K} {cp : ℕ} (G : ℕ → Store K)
    (hD : ∀ j < (Exec.core I).length^(Exec.core I).length,
      G j D = ulist (unrank (Exec.core I).length (Exec.core I).length
        ((Exec.core I).length^(Exec.core I).length-1-j)))
    (hDN : G ((Exec.core I).length^(Exec.core I).length) D =
      ulist (unrank (Exec.core I).length (Exec.core I).length
        ((Exec.core I).length^(Exec.core I).length-1)))
    (hE : ∀ j ≤ (Exec.core I).length^(Exec.core I).length, G j E = [])
    (hB : ∀ j ≤ (Exec.core I).length^(Exec.core I).length, G j B = unary ((Exec.core I).length-1))
    (hT : ∀ j ≤ (Exec.core I).length^(Exec.core I).length, G j T = [])
    (hF : ∀ j ≤ (Exec.core I).length^(Exec.core I).length, G j F = [])
    (hP : ∀ j ≤ (Exec.core I).length^(Exec.core I).length, G j P = [])
    (hP' : ∀ j ≤ (Exec.core I).length^(Exec.core I).length, G j P' = [])
    (hX : ∀ j ≤ (Exec.core I).length^(Exec.core I).length, G j X = [])
    (hY : ∀ j ≤ (Exec.core I).length^(Exec.core I).length, G j Y = [])
    (hX' : ∀ j ≤ (Exec.core I).length^(Exec.core I).length, G j X' = [])
    (hY' : ∀ j ≤ (Exec.core I).length^(Exec.core I).length, G j Y' = [])
    (hBad : ∀ j ≤ (Exec.core I).length^(Exec.core I).length, G j Bad = [])
    (hOk : ∀ j < (Exec.core I).length^(Exec.core I).length,
      OracleOk C C' I' T' Rf Wd Ra Rs Tb (ids (Exec.core I)) I (G j))
    (body : ∀ j < (Exec.core I).length^(Exec.core I).length,
      violations (lessAt (Exec.core I)) ([] : List ℕ) (unrank (Exec.core I).length
        (Exec.core I).length ((Exec.core I).length^(Exec.core I).length-1-j)) = 0 →
      RunsLE p (G j) ((G (j+1))[D ↦ G j D]) cp)
    (skip : ∀ j < (Exec.core I).length^(Exec.core I).length,
      violations (lessAt (Exec.core I)) ([] : List ℕ) (unrank (Exec.core I).length
        (Exec.core I).length ((Exec.core I).length^(Exec.core I).length-1-j)) ≠ 0 →
      (G (j+1))[D ↦ G j D] = G j) :
    RunsLE (orderSweep D E B T F P P' X Y X' Y' R Bad
        (coreOracle C X Y C' I' T' Rf Wd Ra Rs Tb R) p) (G 0)
      (G ((Exec.core I).length^(Exec.core I).length))
      ((Exec.core I).length^(Exec.core I).length*(((Exec.core I).length*
        (5*(Exec.core I).length+12+(Exec.core I).length*(10*(Exec.core I).length+
          (2*(2*((Exec.core I).length*(2*(ids (Exec.core I)).sum+3+1)+(Exec.core I).length+2)+
            (2*(ids (Exec.core I)).sum+3)) + (5*I.n*I.n+3*I.n+4) + 1)+19))+1+
        ((Exec.core I).length*(2*(Exec.core I).length+4)+1)+(cp+2+2*(Exec.core I).length*
          (Exec.core I).length))+(Exec.core I).length*(2*(Exec.core I).length+6)+5)+1) := by
  have hb : 0 < (Exec.core I).length^(Exec.core I).length := by
    rcases Nat.eq_zero_or_pos (Exec.core I).length with e | e
    · simp [e]
    · exact pow_pos e _
  exact orderSweep_runs hs hb (coreOracle_spec hq (Exec.core I)) (oracleOk_steady hd) G
    hD hDN hE hB hT hF hP hP' hX hY hX' hY' hBad hOk body skip

/-! ### Oracles on label numbers

Two oracles in the form of `Oracle`: equality of unary numbers by
comparison, and the table entry of two label numbers by the query. -/

/-- The listed stacks hold the listed contents. -/
def Holds (l : List (K × List Bool)) (s : Store K) : Prop := ∀ e ∈ l, s e.1 = e.2

theorem steady_holds {regs : List K} {l : List (K × List Bool)} (h : ∀ e ∈ l, e.1 ∉ regs) :
    Steady regs (Holds l) := by
  intro s A v hA hOk e he
  have : e.1 ≠ A := fun x => h e he (x ▸ hA)
  rw [Function.update_of_ne this]
  exact hOk e he

/-- Equality of two unary numbers, by comparison. -/
theorem eqOracle_exact {X Y X' Y' R : K} (h : [X,Y,X',Y',R].Nodup) (dm : ℕ) :
    ExactOracle (cmpFlow X Y X' Y' R (· == .eq)) X Y R (fun a b => decide (a = b))
      (Holds [(X',[]),(Y',[])]) dm (fun x y => 3*min x y+3) := by
  intro s x y hx _ hOk hX hY
  have h' := h
  nodup_ne h'
  have g : CmpRegs X Y X' Y' R := by constructor <;> assumption
  exact (cmpFlow_runs g (· == .eq) hX hY (hOk (X',[]) (by simp)) (hOk (Y',[]) (by simp))).congr
    (by simp only [compare_eq_eq]) rfl

theorem eqOracle {X Y X' Y' R : K} (h : [X,Y,X',Y',R].Nodup) (dm : ℕ) :
    Oracle (cmpFlow X Y X' Y' R (· == .eq)) X Y R (fun a b => decide (a = b))
      (Holds [(X',[]),(Y',[])]) dm (3*dm+3) := by
  intro s x y hx hy ok hX hY
  exact (eqOracle_exact h dm s x y hx hy ok hX hY).le (by change 3 * min x y + 3 ≤ 3 * dm + 3; omega)

/-- The table entry of two label numbers, false out of range. -/
def tableAt (I : Input) (a b : ℕ) : Bool :=
  if h : a < I.n ∧ b < I.n then I.ltTable ⟨a,h.1⟩ ⟨b,h.2⟩ else false

/-- Copy the label numbers on `X` and `Y` to the row and column stacks and ask the table. -/
def ask (X Y Rf Wd Ra Rs Tb T R : K) : Flow K :=
  .seq (copyAll X Rf T) (.seq (copyAll Y Ra T) (askTable Rf Wd Ra Rs Tb R))

/-- The stacks of the table query hold the width and the table, the others are empty. -/
def tableReady (Rf Wd Ra Rs Tb T : K) (I : Input) : List (K × List Bool) :=
  [(Rf,[]),(Wd,unary I.n),(Ra,[]),(Rs,[]),(Tb,comparisonBits I),(T,[])]

def askTicks (n x y : ℕ) :=
  (2*x+2) + ((2*y+2) + (queryTicks n x y + 1))

theorem askTicks_le (I : Input) {x y : ℕ} (hx : x < I.n) (hy : y < I.n) :
    askTicks I.n x y ≤ 5*I.n*I.n+7*I.n+9 := by
  have bound : queryTicks I.n x y ≤ 5*I.n*I.n+3*I.n+4 :=
    queryTicks_le I ⟨x,hx⟩ ⟨y,hy⟩
  unfold askTicks
  omega

theorem askOracle_exact {X Y Rf Wd Ra Rs Tb T R : K} (h : [X,Y,Rf,Wd,Ra,Rs,Tb,T,R].Nodup) (I : Input) :
    ExactOracle (ask X Y Rf Wd Ra Rs Tb T R) X Y R (tableAt I) (Holds (tableReady Rf Wd Ra Rs Tb T I))
      I.n (askTicks I.n) := by
  intro s x y hx hy hOk hX hY
  have hf : s Rf = [] := hOk (Rf,[]) (by simp [tableReady])
  have hw : s Wd = unary I.n := hOk (Wd,unary I.n) (by simp [tableReady])
  have ha : s Ra = [] := hOk (Ra,[]) (by simp [tableReady])
  have hs : s Rs = [] := hOk (Rs,[]) (by simp [tableReady])
  have hb : s Tb = comparisonBits I := hOk (Tb,comparisonBits I) (by simp [tableReady])
  have ht : s T = [] := hOk (T,[]) (by simp [tableReady])
  clear hOk
  have h' := h
  nodup_ne h'
  have r1 := copyAll_runs (X := X) (Y := Rf) (T := T) ‹_› ‹_› ‹_› (s := s) ht
  rw [hX,hf,reverse_unary,List.append_nil] at r1
  have r2 := copyAll_runs (X := Y) (Y := Ra) (T := T) ‹_› ‹_› ‹_› (s := s[Rf ↦ unary x])
    (by simp [*])
  rw [Function.update_of_ne ‹Y ≠ Rf›,Function.update_of_ne ‹Ra ≠ Rf›,hY,ha,reverse_unary,
    List.append_nil] at r2
  have r3 := askTable_exact (Rf := Rf) (Wd := Wd) (Ra := Ra) (Rs := Rs) (Tb := Tb) (R := R)
    (by nodup_intro) ⟨x,hx⟩ ⟨y,hy⟩ (s := s[Rf ↦ unary x][Ra ↦ unary y]) (by simp [*])
    (by simp [*]) (by simp [*]) (by simp [*]) (by simp [*])
  refine (r1.seq (r2.seq r3)).congr ?_ ?_
  · have e : tableAt I x y = I.ltTable ⟨x,hx⟩ ⟨y,hy⟩ := by simp [tableAt,hx,hy]
    rw [e]
    funext k
    chain_at k [R,Ra,Rf]
  · simp only [length_unary,askTicks]

theorem askOracle {X Y Rf Wd Ra Rs Tb T R : K} (h : [X,Y,Rf,Wd,Ra,Rs,Tb,T,R].Nodup) (I : Input) :
    Oracle (ask X Y Rf Wd Ra Rs Tb T R) X Y R (tableAt I) (Holds (tableReady Rf Wd Ra Rs Tb T I))
      I.n (5*I.n*I.n+7*I.n+9) := by
  intro s x y hx hy ok hX hY
  exact (askOracle_exact h I s x y hx hy ok hX hY).le (askTicks_le I hx hy)

theorem ExactOracle.swap {Q : Flow K} {X Y R : K} {rel : ℕ → ℕ → Bool} {Ok : Store K → Prop}
    {dm : ℕ} {cq : ℕ → ℕ → ℕ} (h : ExactOracle Q X Y R rel Ok dm cq) :
    ExactOracle Q Y X R (fun a b => rel b a) Ok dm (fun a b => cq b a) :=
  fun s x y hx hy hOk hY hX => h s y x hy hx hOk hX hY

omit [DecidableEq K] in
/-- Stack contents that hold in one store hold in any store that agrees on the listed stacks. -/
theorem Holds.of_agree {l : List (K × List Bool)} {s t : Store K} (hs : Holds l s)
    (h : ∀ e ∈ l, t e.1 = s e.1) : Holds l t := fun e he => (h e he).trans (hs e he)

/-- An oracle answers the converse relation when its two operand stacks trade places. -/
theorem Oracle.swap {Q : Flow K} {X Y R : K} {rel : ℕ → ℕ → Bool} {Ok : Store K → Prop}
    {dm cq : ℕ} (h : Oracle Q X Y R rel Ok dm cq) : Oracle Q Y X R (fun a b => rel b a) Ok dm cq :=
  fun s x y hx hy hOk hY hX => h s y x hy hx hOk hX hY

end HasseCounting.Stack.Odometer
