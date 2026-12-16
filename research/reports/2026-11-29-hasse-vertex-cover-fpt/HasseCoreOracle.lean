import HasseCoreOrders
import HasseMatrixAccess

/-! A comparison oracle for the core-order sweep that reads the input's
comparison table. Two indexed reads copy the label numbers of the core
entries named by `x` and `y` from a unary list. The comparison query of
`HasseMatrixAccess` runs as a routine on five stacks of the caller,
consumes the two numbers and exits with the table entry, which the flow
pushes. With the core of the input, the order sweep runs on this oracle. -/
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

theorem queryRoutine_trace (s : Store Empty) (I : Input) (i j : Fin I.n) :
    ∃ c ≤ 5*I.n*I.n+3*I.n+4, Trace queryRoutine.prog (some (.inl .row))
      (Row.store s (comparisonBits I) i.val I.n j.val 0) (some (.inr (I.ltTable i j)))
      (Row.store s (comparisonBits I) 0 I.n 0 0) c := by
  obtain ⟨h,hc⟩ := Row.query_trace s I i j
  exact ⟨_,hc,routineOf_trace (fun l => by cases l <;> simp [queryExit,Row.query]) rfl rfl h⟩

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

/-- Read the label numbers of the core entries named on `X` and `Y`, compare
them in the table and push the answer on `R`. -/
def coreOracle (C X Y C' I' T Rf Wd Ra Rs Tb R : K) : Flow K :=
  .seq (nth C X Rf C' I' T) (.seq (nth C Y Ra C' I' T)
    (.call (queryRoutine.onto (wireAt Rf Wd Ra Rs Tb)) .row fun d => put R d))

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

/-- The oracle answers `lessAt cs` for all entries below the length of `cs`. -/
theorem coreOracle_spec {C X Y C' I' T Rf Wd Ra Rs Tb R : K}
    (h : [C,X,Y,C',I',T,Rf,Wd,Ra,Rs,Tb,R].Nodup) {I : Input} (cs : List (Vertex I)) :
    Oracle (coreOracle C X Y C' I' T Rf Wd Ra Rs Tb R) X Y R (lessAt cs)
      (OracleOk C C' I' T Rf Wd Ra Rs Tb (ids cs) I) cs.length
      (2*(2*(cs.length*(2*(ids cs).sum+3+1)+cs.length+2)+(2*(ids cs).sum+3)) +
        (5*I.n*I.n+3*I.n+4) + 1) := by
  have h' := h
  nodup_ne h'
  intro s x y hx hy ⟨hC,hC',hI',hT,hRf,hWd,hRa,hRs,hTb⟩ hX hY
  have hl : (ids cs).length = cs.length := List.length_map _
  -- the label number of entry `x`
  have g1 : NthRegs C X Rf C' I' T := by constructor <;> assumption
  have r1 := nth_runs g1 (ids cs) x (by rw [hl]; exact hx) hC hX hC' hI' hT
  rw [hRf,List.append_nil] at r1
  let s1 := s[Rf ↦ unary (ids cs)[x]]
  -- the label number of entry `y`
  have g2 : NthRegs C Y Ra C' I' T := by constructor <;> assumption
  have r2 := nth_runs g2 (ids cs) y (by rw [hl]; exact hy) (s := s1) (by simp [s1, *])
    (by simp [s1, *]) (by simp [s1, *]) (by simp [s1, *]) (by simp [s1, *])
  rw [show s1 Ra = [] by simp [s1, *],List.append_nil] at r2
  let s2 := s1[Ra ↦ unary (ids cs)[y]]
  -- the table entry
  have hn : [Rf,Wd,Ra,Rs,Tb].Nodup := by nodup_intro
  obtain ⟨c,hc,tr⟩ := queryRoutine_trace (fun k => k.elim) I cs[x].id cs[y].id
  have tr' := Routine.onto_trace (wireRename hn) queryRoutine s2 tr
  rw [embed_query hn s2 _ _ _ I.n _ (by simp [s2,s1,ids, *]) (by simp [s2,s1, *])
      (by simp [s2,s1,ids, *]) (by simp [s2,s1, *]) (by simp [s2,s1, *]),
    embed_query_done hn s2 _ _ I.n (by simp [s2,s1, *]) (by simp [s2,s1, *])
      (by simp [s2,s1, *])] at tr'
  have r3 := RunsLE.call (k := fun d => put R d) tr' ((put_runs R _ _).le le_rfl)
  rw [← lessAt_vertex cs hx hy] at r3
  refine (r1.seq (r2.seq r3)).congr rfl ?_ ?_
  · funext k
    simp only [s2,s1,Function.update_apply]
    split_ifs <;> simp_all
  · have e1 := Nat.mul_le_mul_right (2*(ids cs).sum+3+1) hx.le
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

end HasseCounting.Stack.Odometer
