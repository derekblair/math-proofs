import HasseTypeNumbers
import HasseMetered

/-! The census of one core order on stacks. The order is a word of indices
into the unary list of core label numbers. For each label of the input,
three passes over the word compute the scans of `HasseTypeNumbers`: a
forward pass for the position of the label, a backward pass for the first
later entry above it and a forward pass for the last entry below it. Each
pass reads the label number of every entry and asks an oracle flow about it.
The type number is assembled in unary from the three scans and the census
entry of that type is incremented in place. -/
namespace HasseCounting.Stack.Census
open HasseVertexCoverFPT Odometer

variable {K : Type} [DecidableEq K]

local notation:max s "[" k " ↦ " v "]" => Function.update s k v

/-! ### Passes over a word -/

/-- Replace the contents of `A` by a copy of `P`. -/
def mark (P A T : K) : Flow K := .seq (dropAll A) (copyAll P A T)

theorem mark_runs {P A T : K} (h : [P,A,T].Nodup) {s : Store K} {p a : ℕ}
    (hP : s P = unary p) (hA : s A = unary a) (hT : s T = []) :
    Runs (mark P A T) s (s[A ↦ unary p]) (a + 2*p + 3) := by
  have h' := h
  nodup_ne h'
  refine ((dropAll_eq (A := A) (unary a) hA).seq (copyAll_runs (X := P) (Y := A) (T := T)
    ‹_› ‹_› ‹_› (s := s[A ↦ []]) (by simp [*]))).congr ?_ (by simp [*]; omega)
  simp [*]

/-- Copy onto `U` the core label numbered by the leading digit of `S`. -/
def fetch (S C Ix U C' I' T : K) : Flow K :=
  .seq (peekRun S Ix T) (.seq (nth C Ix U C' I' T) (dropAll Ix))

def fetchTicks (l : List ℕ) (d : ℕ) := (2*d+3) + (nthTicks l d + (d+1))

theorem fetch_runs {S C Ix U C' I' T : K} (h : [S,C,Ix,U,C',I',T].Nodup) (l : List ℕ)
    {d : ℕ} (hd : d < l.length) {s : Store K} {r : List Bool}
    (hS : s S = unary d ++ false :: r) (hC : s C = ulist l) (hIx : s Ix = []) (hU : s U = [])
    (hC' : s C' = []) (hI' : s I' = []) (hT : s T = []) :
    Metered (fetch S C Ix U C' I' T) s (s[U ↦ unary l[d]]) (fetchTicks l d)
      (3*d + 2*(d*(2*l.sum+3+1)+d+2) + (2*l.sum+3) + 4) := by
  have h' := h
  nodup_ne h'
  have r1 := peekRun_runs (C := S) (X := Ix) (T := T) ‹_› ‹_› ‹_› hS hT
  have g : NthRegs C Ix U C' I' T := by constructor <;> assumption
  have r2 := nth_exact g l d hd (s := s[Ix ↦ unary d ++ s Ix]) (by simp [*]) (by simp [*])
    (by simp [*]) (by simp [*]) (by simp [*])
  have r3 := dropAll_eq (A := Ix) (unary d)
    (s := (s[Ix ↦ unary d ++ s Ix])[U ↦ unary l[d] ++ (s[Ix ↦ unary d ++ s Ix]) U]) (by simp [*])
  refine ⟨(r1.seq (r2.seq r3)).congr ?_ ?_, ?_⟩
  · funext k
    simp only [Function.update_apply]
    split_ifs <;> simp_all
  · rw [fetchTicks,nthTicks,List.getD_eq_getElem _ _ hd,length_unary]
  · have := nthTicks_le l d hd
    unfold fetchTicks
    omega

/-- One position of a pass: count the position, fetch the label of the leading
digit of `S`, ask the oracle, record the position on `A` when it answers true,
then move the digit to `S'`. -/
def passStep (S S' Pq C Ix U C' I' T A R : K) (Q : Flow K) : Flow K :=
  .seq (put Pq true) (.seq (fetch S C Ix U C' I' T) (.seq Q
    (.seq (guard R (mark Pq A T)) (.seq (dropAll U) (transferRun S S' T)))))

/-- Run `passStep` on every digit of `S`, moving the word reversed onto `S'`. -/
def pass (S S' Pq C Ix U C' I' T A R : K) (Q : Flow K) : Flow K :=
  .loop (peekCode S) (passStep S S' Pq C Ix U C' I' T A R Q)

def markTicks (b : Bool) (p a : ℕ) := (if b then a + 2*p + 3 else 0) + 1

theorem guard_mark_runs {R P A T : K} (h : [R,P,A,T].Nodup) (b : Bool) {s : Store K}
    {rest : List Bool} {p a : ℕ} (hR : s R = b :: rest) (hP : s P = unary p) (hA : s A = unary a)
    (hT : s T = []) :
    Metered (guard R (mark P A T)) s (s[R ↦ rest][A ↦ unary (if b then p else a)])
      (markTicks b p a) (a + 2*p + 4) := by
  have h' := h
  nodup_ne h'
  cases b with
  | true =>
    have e : execute (popCode R) s = (some true,s[R ↦ rest]) := by simp [popCode,execute,hR]
    exact ⟨.yes e (mark_runs (P := P) (A := A) (T := T) (p := p) (a := a)
      (by nodup_intro) (s := s[R ↦ rest]) (by simp [*])
      (by simp [*]) (by simp [*])), le_rfl⟩
  | false =>
    have e : execute (popCode R) s = (some false,s[R ↦ rest]) := by simp [popCode,execute,hR]
    refine ⟨(Runs.no e Runs.nop).congr ?_ rfl, by simp [markTicks] <;> omega⟩
    funext k
    simp only [Function.update_apply]
    split_ifs <;> simp_all

/-- A bound on one position of a pass over indices into a list of length `h`
with sum `S`, label numbers below `dm` and an oracle of cost at most `cq`. -/
def stepCost (h S dm cq : ℕ) : ℕ := 2*(h*(2*S+3+1)+h+2) + 2*S + 8*h + dm + cq + 14

def stepTicks (rel : ℕ → ℕ → Bool) (price : ℕ → ℕ → ℕ) (l : List ℕ) (v d p a : ℕ) :=
  let x := l.getD d 0
  1 + (fetchTicks l d + (price x v + (markTicks (rel x v) (p+1) a + ((x+1) + (2*d+3)))))

theorem passStep_runs {S S' Pq C Ix U C' I' T A R V : K}
    (h : [S,S',Pq,C,Ix,U,C',I',T,A,R,V].Nodup)
    {Q : Flow K} {rel : ℕ → ℕ → Bool} {Ok : Store K → Prop} {dm cq : ℕ}
    {price : ℕ → ℕ → ℕ} (hQ : ExactOracle Q U V R rel Ok dm price)
    (le : ∀ x y, x < dm → y < dm → price x y ≤ cq)
    (hS : Steady [S,S',Pq,C,Ix,U,C',I',T,A,R] Ok)
    (l : List ℕ) (hl : ∀ a ∈ l, a < dm) {v : ℕ} (hv : v < dm)
    {d p a : ℕ} (hd : d < l.length) (ha : a ≤ p) (hp : p < l.length) {s : Store K} {r : List Bool}
    (hS0 : s S = unary d ++ false :: r) (hC : s C = ulist l) (hPq : s Pq = unary p)
    (hA : s A = unary a) (hV : s V = unary v) (hIx : s Ix = []) (hU : s U = []) (hC' : s C' = [])
    (hI' : s I' = []) (hT : s T = []) (hOk : Ok s) :
    Metered (passStep S S' Pq C Ix U C' I' T A R Q) s
      (s[S ↦ r][S' ↦ unary d ++ false :: s S'][Pq ↦ unary (p+1)]
        [A ↦ unary (if rel l[d] v then p+1 else a)])
      (stepTicks rel price l v d p a) (stepCost l.length l.sum dm cq) := by
  have h' := h
  nodup_ne h'
  have hld : l[d] < dm := hl _ (List.getElem_mem hd)
  have r1 := Metered.fixed (put_runs Pq true s)
  rw [hPq,← unary_succ] at r1
  let s1 := s[Pq ↦ unary (p+1)]
  have r2 := fetch_runs (S := S) (C := C) (Ix := Ix) (U := U) (C' := C') (I' := I') (T := T)
    (by nodup_intro) l hd (s := s1) (r := r) (by simp [s1, *]) (by simp [s1, *]) (by simp [s1, *])
    (by simp [s1, *]) (by simp [s1, *]) (by simp [s1, *]) (by simp [s1, *])
  let s2 := s1[U ↦ unary l[d]]
  have r3 : Metered Q s2 (s2[R ↦ rel l[d] v :: s2 R]) (price l[d] v) cq :=
    ⟨hQ s2 l[d] v hld hv (hS _ _ _ (by simp) (hS _ _ _ (by simp) hOk)) (by simp [s2])
      (by simp [s2,s1, *]), le _ _ hld hv⟩
  have r4 := guard_mark_runs (R := R) (P := Pq) (A := A) (T := T) (by nodup_intro) (rel l[d] v)
    (s := s2[R ↦ rel l[d] v :: s2 R]) (rest := s2 R) (p := p+1) (a := a) (by simp)
    (by simp [s2,s1, *]) (by simp [s2,s1, *]) (by simp [s2,s1, *])
  let s4 := (s2[R ↦ rel l[d] v :: s2 R])[R ↦ s2 R][A ↦ unary (if rel l[d] v then p+1 else a)]
  have r5 := dropAll_eq (A := U) (unary l[d]) (s := s4) (by simp [s4,s2, *])
  have r6 := transferRun_runs (A := S) (B := S') (T := T) ‹_› ‹_› ‹_› (s := s4[U ↦ []]) (a := d)
    (r := r) (by simp [s4,s2,s1, *]) (by simp [s4,s2,s1, *])
  refine (r1.seq (r2.seq (r3.seq (r4.seq ((Metered.fixed r5).seq (Metered.fixed r6)))))).congr ?_ ?_ ?_
  · clear r1 r2 r3 r4 r5 r6 hQ hS hOk hl
    simp only [s4,s2,s1]
    funext k
    chain_at k [S',S,Pq,A,U,R]
  · rw [stepTicks,List.getD_eq_getElem _ _ hd,length_unary]
  · have : d*(2*l.sum+3+1) ≤ l.length*(2*l.sum+3+1) := Nat.mul_le_mul_right _ hd.le
    simp only [stepCost,length_unary]
    omega

theorem peek_ulist_cons (S : K) (d : ℕ) (ws : List ℕ) {s : Store K} (hS : s S = ulist (d :: ws)) :
    execute (peekCode S) s = (some true,s) := by
  rw [ulist_cons] at hS
  cases d with
  | zero => simp [peekCode,execute,hS]
  | succ d => simp [peekCode,execute,hS,unary_succ]

/-- The cost of overwriting a previous hit uses its old position. -/
def passTicks (rel : ℕ → ℕ → Bool) (price : ℕ → ℕ → ℕ) (l : List ℕ) (v : ℕ) :
    List ℕ → ℕ → ℕ → ℕ
  | [], _, _ => 1
  | d :: ws, p, a => stepTicks rel price l v d p a +
      passTicks rel price l v ws (p+1) (if rel (l.getD d 0) v then p+1 else a) + 1

theorem pass_runs {S S' Pq C Ix U C' I' T A R V : K}
    (h : [S,S',Pq,C,Ix,U,C',I',T,A,R,V].Nodup)
    {Q : Flow K} {rel : ℕ → ℕ → Bool} {Ok : Store K → Prop} {dm cq : ℕ}
    {price : ℕ → ℕ → ℕ} (hQ : ExactOracle Q U V R rel Ok dm price)
    (le : ∀ x y, x < dm → y < dm → price x y ≤ cq)
    (hS : Steady [S,S',Pq,C,Ix,U,C',I',T,A,R] Ok)
    (l : List ℕ) (hl : ∀ a ∈ l, a < dm) {v : ℕ} (hv : v < dm)
    (ws : List ℕ) (hws : ∀ d ∈ ws, d < l.length) {p a : ℕ} (ha : a ≤ p)
    (hp : p + ws.length ≤ l.length) {s : Store K}
    (hS0 : s S = ulist ws) (hC : s C = ulist l) (hPq : s Pq = unary p) (hA : s A = unary a)
    (hV : s V = unary v) (hIx : s Ix = []) (hU : s U = []) (hC' : s C' = []) (hI' : s I' = [])
    (hT : s T = []) (hOk : Ok s) :
    Metered (pass S S' Pq C Ix U C' I' T A R Q) s
      (s[S ↦ []][S' ↦ ulist ws.reverse ++ s S'][Pq ↦ unary (p + ws.length)]
        [A ↦ unary (lowScan (fun d => rel (l.getD d 0) v) ws p a)])
      (passTicks rel price l v ws p a) (ws.length * (stepCost l.length l.sum dm cq + 1) + 1) := by
  have h' := h
  nodup_ne h'
  induction ws generalizing s p a with
  | nil =>
    refine ⟨(Runs.exit (t := s) (by simp [peekCode,execute,hS0])).congr ?_ rfl,
      by simp [passTicks]⟩
    clear hQ hS hOk hl
    funext k
    simp only [Function.update_apply]
    split_ifs <;> simp_all [lowScan]
  | cons d ws ih =>
    have hd : d < l.length := hws d (by simp)
    have st := passStep_runs h hQ le hS l hl hv hd ha (by simp at hp; omega) (r := ulist ws)
      (by rw [hS0,ulist_cons]) hC hPq hA hV hIx hU hC' hI' hT hOk
    let s1 := s[S ↦ ulist ws][S' ↦ unary d ++ false :: s S'][Pq ↦ unary (p+1)]
      [A ↦ unary (if rel l[d] v then p+1 else a)]
    have g := ih (fun e he => hws e (by simp [he])) (s := s1) (p := p+1)
      (a := if rel l[d] v then p+1 else a) (by split <;> omega) (by simp at hp; omega)
      (by simp [s1, *]) (by simp [s1, *]) (by simp [s1, *]) (by simp [s1, *]) (by simp [s1, *])
      (by simp [s1, *]) (by simp [s1, *]) (by simp [s1, *]) (by simp [s1, *]) (by simp [s1, *])
      (hS _ _ _ (by simp) (hS _ _ _ (by simp) (hS _ _ _ (by simp) (hS _ _ _ (by simp) hOk))))
    rw [show p + 1 + ws.length = p + (d :: ws).length by simp; omega] at g
    refine ⟨(Runs.again (peek_ulist_cons S d ws hS0) st.run g.run).congr ?_ ?_, ?_⟩
    · have e : lowScan (fun d => rel (l.getD d 0) v) (d :: ws) p a =
          lowScan (fun d => rel (l.getD d 0) v) ws (p+1) (if rel l[d] v then p+1 else a) := by
        rw [lowScan,List.getD_eq_getElem _ _ hd]
      rw [e,List.reverse_cons,ulist_append]
      clear st g ih hQ hS hOk hl e
      simp only [s1]
      funext k
      chain_at k [S',S,Pq,A]
    · rw [passTicks,List.getD_eq_getElem _ _ hd]
    · have stepLe := st.bound
      have restLe := g.bound
      rw [passTicks,List.getD_eq_getElem _ _ hd,List.length_cons,Nat.succ_mul]
      omega

/-! ### Type numbers and the census list -/

/-- Assemble on `N` the type number `typeVal m e b l` from the scans on `E`, `B`
and `L` and the order's length on `M`, and clear the scans. -/
def typeFlow (E B L L' M N T : K) : Flow K :=
  .seq (.test (emptyCode E)
      (.seq (copyAll M N T) (.seq (moveAll B N) (times L L' (.seq (copyAll M N T) (put N true)))))
      (.seq (drop E) (moveAll E N)))
    (.seq (dropAll B) (dropAll L))

/-- On a core hit, the position alone supplies the type. -/
def typeTicks (m e b l : ℕ) :=
  if e = 0 then b + 2*m + l*(2*m+3+1) + 2*l + 8 else e + b + l + 4

theorem typeFlow_runs {E B L L' M N T : K} (h : [E,B,L,L',M,N,T].Nodup) {s : Store K}
    {e b l m : ℕ} (hE : s E = unary e) (hB : s B = unary b) (hL : s L = unary l)
    (hL' : s L' = []) (hM : s M = unary m) (hN : s N = []) (hT : s T = []) :
    Metered (typeFlow E B L L' M N T) s (s[E ↦ []][B ↦ []][L ↦ []][N ↦ unary (typeVal m e b l)])
      (typeTicks m e b l) (e + b + 2*m + l*(2*m+3+1) + 2*l + 8) := by
  have h' := h
  nodup_ne h'
  cases e with
  | zero =>
    have ex : execute (emptyCode E) s = (some true,s) := by simp [emptyCode,execute,hE]
    have r1 := copyAll_runs (X := M) (Y := N) (T := T) ‹_› ‹_› ‹_› (s := s) hT
    rw [hM,hN,reverse_unary,List.append_nil] at r1
    have r2 := moveAll_runs (A := B) (B := N) ‹_› (s[N ↦ unary m])
    rw [Function.update_of_ne ‹B ≠ N›,hB,Function.update_self,reverse_unary,← unary_add] at r2
    let S : ℕ → Store K := fun j => s[N ↦ unary m][B ↦ []][N ↦ unary (j*(m+1) + (b+m))]
    have body : ∀ j < l, Runs (.seq (copyAll M N T) (put N true)) (S j) (S (j+1)) (2*m+3) := by
      intro j _
      have c1 := copyAll_runs (X := M) (Y := N) (T := T) ‹_› ‹_› ‹_› (s := S j) (by simp [S, *])
      have c2 := put_runs N true ((S j)[N ↦ ((S j) M).reverse ++ (S j) N])
      refine (c1.seq c2).congr ?_ (by simp [S, *])
      have e : true :: (unary m ++ unary (j*(m+1) + (b+m))) = unary ((j+1)*(m+1) + (b+m)) := by
        rw [← unary_add,← unary_succ]
        congr 1
        ring
      simp only [S,Function.update_self,Function.update_idem,Function.update_of_ne ‹M ≠ N›,
        Function.update_of_ne ‹M ≠ B›,hM,reverse_unary,e]
    have av : ∀ Z, Z ≠ M → Z ≠ N → Z ≠ T → (Flow.seq (copyAll M N T) (put N true)).Avoids Z := by
      intro Z h1 h2 h3
      simp [copyAll,forkAll,forkCode,moveAll,allCode,put,Flow.Avoids,Code.avoids,h1.symm,h2.symm,
        h3.symm]
    have r3 := times_const ‹L ≠ L'› (av L ‹_› ‹_› ‹_›) (av L' ‹_› ‹_› ‹_›) l S _ body
    have s0 : (S 0)[L ↦ unary l][L' ↦ []] = s[N ↦ unary m][B ↦ []][N ↦ unary (b+m)] := by
      simp only [S,Nat.zero_mul,Nat.zero_add]
      funext k
      chain_at k [L',L,N,B]
    rw [s0] at r3
    have r4 := dropAll_eq (A := B) [] (s := (S l)[L ↦ unary l][L' ↦ []]) (by simp [S, *])
    have r5 := dropAll_eq (A := L) (unary l)
      (s := (S l)[L ↦ unary l][L' ↦ []][B ↦ []]) (by simp [S, *])
    refine ⟨((Runs.yes ex (r1.seq (r2.seq r3))).seq (r4.seq r5)).congr ?_ ?_,
      by simp [typeTicks]⟩
    · have e : l*(m+1) + (b+m) = typeVal m 0 b l := by
        simp only [typeVal,↓reduceIte]
        ring
      clear r1 r2 r3 r4 r5 body av s0
      simp only [S,e]
      funext k
      chain_at k [L,B,L',N,E]
    · simp only [typeTicks,↓reduceIte,length_unary,List.length_nil]
      omega
  | succ e =>
    have ex : execute (emptyCode E) s = (some false,s) := by
      simp [emptyCode,execute,hE,unary_succ]
    have r1 := drop_runs E s
    rw [hE,unary_succ,List.tail_cons] at r1
    have r2 := moveAll_runs (A := E) (B := N) ‹_› (s[E ↦ unary e])
    have r3 := dropAll_eq (A := B) (unary b)
      (s := (s[E ↦ unary e])[E ↦ []][N ↦ ((s[E ↦ unary e]) E).reverse ++ (s[E ↦ unary e]) N])
      (by simp [*])
    have r4 := dropAll_eq (A := L) (unary l)
      (s := ((s[E ↦ unary e])[E ↦ []][N ↦ ((s[E ↦ unary e]) E).reverse ++ (s[E ↦ unary e]) N])
        [B ↦ []]) (by simp [*])
    refine ⟨((Runs.no ex (r1.seq r2)).seq (r3.seq r4)).congr ?_ ?_,
      by simp only [typeTicks,Nat.succ_ne_zero,↓reduceIte]; omega⟩
    · have e' : typeVal m (e+1) b l = e := by simp [typeVal]
      rw [e']
      clear r1 r2 r3 r4
      funext k
      chain_at k [L,B,N,E]
    · simp only [typeTicks,Nat.succ_ne_zero,↓reduceIte,length_unary,Function.update_self]
      omega

/-! ### One census step -/

/-- Names of the census stacks. -/
inductive Reg
  | core | width | table | word | word' | size | census | census' | pos | index | label
  | label' | vertex | vertex' | bit | row | col | scratch | temp | temp' | core' | index'
  | eq | back | low | low' | num | num' | count
  deriving DecidableEq

/-- Scratch stacks of the census, empty between steps. -/
def scratch : List Reg :=
  [.word',.census',.pos,.index,.label,.label',.vertex',.row,.col,.scratch,.temp,.temp',.core',
    .index',.eq,.back,.low,.low',.num,.num']

section Step

variable (r : Reg → K)

/-- The forward pass over the word for the position of the label on `vertex` in the order. -/
def eqPass : Flow K :=
  pass (r .word) (r .word') (r .pos) (r .core) (r .index) (r .label) (r .core') (r .index')
    (r .temp) (r .eq) (r .bit)
    (cmpFlow (r .label) (r .vertex) (r .label') (r .vertex') (r .bit) (· == .eq))

/-- The backward pass over the reversed word for the first entry of the order above
the label on `vertex`. -/
def backPass : Flow K :=
  pass (r .word') (r .word) (r .pos) (r .core) (r .index) (r .label) (r .core') (r .index')
    (r .temp) (r .back) (r .bit)
    (ask (r .vertex) (r .label) (r .row) (r .width) (r .col) (r .scratch) (r .table) (r .temp')
      (r .bit))

/-- The forward pass over the word for the last entry of the order below the label on
`vertex`. -/
def lowPass : Flow K :=
  pass (r .word) (r .word') (r .pos) (r .core) (r .index) (r .label) (r .core') (r .index')
    (r .temp) (r .low) (r .bit)
    (ask (r .label) (r .vertex) (r .row) (r .width) (r .col) (r .scratch) (r .table) (r .temp')
      (r .bit))

/-- Count the label on `vertex` in the census and advance to the next label. -/
def labelStep : Flow K :=
  .seq (eqPass r) (.seq (dropAll (r .pos)) (.seq (backPass r) (.seq (dropAll (r .pos))
    (.seq (lowPass r) (.seq (dropAll (r .pos)) (.seq (transferAll (r .word') (r .word) (r .temp))
    (.seq (typeFlow (r .eq) (r .back) (r .low) (r .low') (r .size) (r .num) (r .temp))
    (.seq (bumpFlow (r .census) (r .census') (r .num) (r .num') (r .temp))
      (put (r .vertex) true)))))))))

/-- The inputs of the census are in place and the scratch stacks are empty. -/
structure Ready (I : Input) (w : List ℕ) (s : Store K) : Prop where
  core : s (r .core) = ulist (ids (Exec.core I))
  width : s (r .width) = unary I.n
  table : s (r .table) = comparisonBits I
  word : s (r .word) = ulist w
  size : s (r .size) = unary (Exec.core I).length
  empty : ∀ x ∈ scratch, s (r x) = []

/-- The type number of the label `v` from the scans of the digit word `w` of a core order. -/
def digitType (I : Input) (w : List ℕ) (v : ℕ) : ℕ :=
  typeVal (Exec.core I).length
    (lowScan (fun d => decide ((ids (Exec.core I)).getD d 0 = v)) w 0 0)
    (lowScan (fun d => tableAt I v ((ids (Exec.core I)).getD d 0)) w.reverse 0 0)
    (lowScan (fun d => tableAt I ((ids (Exec.core I)).getD d 0) v) w 0 0)

theorem typeVal_lt {m e b l : ℕ} (he : e ≤ m) (hb : b ≤ m) (hl : l ≤ m) :
    typeVal m e b l < types m := by
  have : (m+1)*l ≤ (m+1)*m := Nat.mul_le_mul_left _ hl
  have : (m+1)*(m+1) = (m+1)*m + (m+1) := by ring
  unfold typeVal types
  split <;> omega

/-- A bound on one census step for an order of length `m` whose label numbers sum
to `S`, with `n` labels and `T` types. -/
def labelCost (m S n T : ℕ) : ℕ :=
  (m*(stepCost m S n (3*n+3) + 1) + 1) + (m+1)
    + 2*((m*(stepCost m S n (5*n*n+7*n+9) + 1) + 1) + (m+1))
    + (m*(2*m+4) + 1) + (6*m + m*(2*m+3+1) + 8)
    + (2*(T*(2*n+3+1)+T+2) + T + 2) + 1

/-- The backward scan swaps the operands as well as reversing the word.
The increment crosses the partial counts preceding the selected type. -/
def labelTicks (I : Input) (w : List ℕ) (v : ℕ) (L : List ℕ) :=
  let l := ids (Exec.core I)
  let e := lowScan (fun d => decide (l.getD d 0 = v)) w 0 0
  let b := lowScan (fun d => tableAt I v (l.getD d 0)) w.reverse 0 0
  let a := lowScan (fun d => tableAt I (l.getD d 0) v) w 0 0
  let f := passTicks (fun x y => decide (x = y)) (fun x y => 3*min x y+3) l v w 0 0
  let g := passTicks (fun x y => tableAt I y x) (fun x y => askTicks I.n y x) l v w.reverse 0 0
  let h := passTicks (tableAt I) (askTicks I.n) l v w 0 0
  let t := digitType I w v
  f + (w.length+1) + g + (w.reverse.length+1) + h + (w.length+1) +
    ((w.reverse.map fun d => 2*d+4).sum + 1) + typeTicks (Exec.core I).length e b a +
    (2*seekTicks L t + t + 2) + 1

theorem labelStep_runs (hr : Function.Injective r) {I : Input} {w : List ℕ}
    (hw : ∀ d ∈ w, d < (Exec.core I).length) (hm : w.length = (Exec.core I).length)
    {v : ℕ} (hv : v < I.n) {L : List ℕ} (hL : L.length = types (Exec.core I).length)
    (hLs : L.sum ≤ I.n) {s : Store K} (hs : Ready r I w s) (hV : s (r .vertex) = unary v)
    (hC : s (r .census) = ulist L) :
    Metered (labelStep r) s
      (s[r .census ↦ ulist (bump L (digitType I w v))][r .vertex ↦ unary (v+1)])
      (labelTicks I w v L) (labelCost (Exec.core I).length (ids (Exec.core I)).sum I.n
        (types (Exec.core I).length)) := by
  have hr' : ∀ a b, r a = r b ↔ a = b := fun a b => hr.eq_iff
  have E := hs.empty
  have hnd : ∀ l : List Reg, l.Nodup → (l.map r).Nodup := fun l hl => hl.map hr
  have hl : ∀ a ∈ ids (Exec.core I), a < I.n := by
    intro a ha
    simp only [ids,List.mem_map] at ha
    obtain ⟨x,-,rfl⟩ := ha
    exact x.id.isLt
  have hlen : (ids (Exec.core I)).length = (Exec.core I).length := by simp [ids]
  have hw' : ∀ d ∈ w, d < (ids (Exec.core I)).length := by rwa [hlen]
  have hwr : ∀ d ∈ w.reverse, d < (ids (Exec.core I)).length := by simpa using hw'
  have tready : Holds (tableReady (r .row) (r .width) (r .col) (r .scratch) (r .table) (r .temp') I)
      s := by
    intro e he
    simp only [tableReady,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact E _ (by decide) | exact hs.width | exact hs.table
  -- the forward pass for the position
  have p1 := pass_runs (cq := 3*I.n+3) (S := r .word) (S' := r .word') (Pq := r .pos) (C := r .core) (Ix := r .index)
    (U := r .label) (C' := r .core') (I' := r .index') (T := r .temp) (A := r .eq) (R := r .bit)
    (V := r .vertex)
    (hnd [.word,.word',.pos,.core,.index,.label,.core',.index',.temp,.eq,.bit,.vertex] (by decide))
    (eqOracle_exact (hnd [.label,.vertex,.label',.vertex',.bit] (by decide)) I.n)
    (fun x y hx _ => by have := min_le_left x y; omega)
    (steady_holds (by simp [hr'])) (ids (Exec.core I)) hl hv w hw' (p := 0) (a := 0) le_rfl
    (by omega) (s := s) hs.word hs.core (E .pos (by decide)) (E .eq (by decide)) hV
    (E .index (by decide)) (E .label (by decide)) (E .core' (by decide)) (E .index' (by decide))
    (E .temp (by decide))
    (fun e he => by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with rfl | rfl <;> exact E _ (by decide))
  have z_word' := E .word' (by decide)
  have z_census' := E .census' (by decide)
  have z_pos := E .pos (by decide)
  have z_index := E .index (by decide)
  have z_label := E .label (by decide)
  have z_label' := E .label' (by decide)
  have z_vertex' := E .vertex' (by decide)
  have z_row := E .row (by decide)
  have z_col := E .col (by decide)
  have z_scratch := E .scratch (by decide)
  have z_temp := E .temp (by decide)
  have z_temp' := E .temp' (by decide)
  have z_core' := E .core' (by decide)
  have z_index' := E .index' (by decide)
  have z_eq := E .eq (by decide)
  have z_back := E .back (by decide)
  have z_low := E .low (by decide)
  have z_low' := E .low' (by decide)
  have z_num := E .num (by decide)
  have z_num' := E .num' (by decide)
  have h_core := hs.core
  have h_width := hs.width
  have h_table := hs.table
  have h_word := hs.word
  have h_size := hs.size
  clear E
  let e1 := lowScan (fun d => decide ((ids (Exec.core I)).getD d 0 = v)) w 0 0
  let s1 := s[r .word ↦ []][r .word' ↦ ulist w.reverse ++ s (r .word')]
    [r .pos ↦ unary (0 + w.length)][r .eq ↦ unary e1]
  have d1 := dropAll_eq (A := r .pos) (unary (0 + w.length)) (s := s1) (by simp [s1,hr'])
  let s1' := s1[r .pos ↦ []]
  -- the backward pass for the back endpoint
  have p2 := pass_runs (cq := 5*I.n*I.n+7*I.n+9) (S := r .word') (S' := r .word) (Pq := r .pos) (C := r .core)
    (Ix := r .index) (U := r .label) (C' := r .core') (I' := r .index') (T := r .temp)
    (A := r .back) (R := r .bit) (V := r .vertex)
    (hnd [.word',.word,.pos,.core,.index,.label,.core',.index',.temp,.back,.bit,.vertex] (by decide))
    (ExactOracle.swap (askOracle_exact (X := r .vertex) (Y := r .label) (Rf := r .row) (Wd := r .width)
      (Ra := r .col) (Rs := r .scratch) (Tb := r .table) (T := r .temp') (R := r .bit)
      (hnd [.vertex,.label,.row,.width,.col,.scratch,.table,.temp',.bit] (by decide)) I))
    (fun _ _ hx hy => askTicks_le I hy hx)
    (steady_holds (by simp [tableReady,hr'])) (ids (Exec.core I)) hl hv w.reverse hwr (p := 0)
    (a := 0) le_rfl (by simp; omega) (s := s1') (by simp [s1',s1, *]) (by simp [s1',s1, *])
    (by simp [s1',s1, *]) (by simp [s1',s1, *]) (by simp [s1',s1, *])
    (by simp [s1',s1, *]) (by simp [s1',s1, *]) (by simp [s1',s1, *])
    (by simp [s1',s1, *]) (by simp [s1',s1, *])
    (tready.of_agree (by simp [tableReady,s1',s1,hr']))
  let e2 := lowScan (fun d => tableAt I v ((ids (Exec.core I)).getD d 0)) w.reverse 0 0
  let s2 := s1'[r .word' ↦ []][r .word ↦ ulist w.reverse.reverse ++ s1' (r .word)]
    [r .pos ↦ unary (0 + w.reverse.length)][r .back ↦ unary e2]
  have d2 := dropAll_eq (A := r .pos) (unary (0 + w.reverse.length)) (s := s2) (by simp [s2,hr'])
  let s2' := s2[r .pos ↦ []]
  -- the forward pass for the lower endpoint
  have p3 := pass_runs (cq := 5*I.n*I.n+7*I.n+9) (S := r .word) (S' := r .word') (Pq := r .pos) (C := r .core)
    (Ix := r .index) (U := r .label) (C' := r .core') (I' := r .index') (T := r .temp)
    (A := r .low) (R := r .bit) (V := r .vertex)
    (hnd [.word,.word',.pos,.core,.index,.label,.core',.index',.temp,.low,.bit,.vertex] (by decide))
    (askOracle_exact (X := r .label) (Y := r .vertex) (Rf := r .row) (Wd := r .width)
      (Ra := r .col) (Rs := r .scratch) (Tb := r .table) (T := r .temp') (R := r .bit)
      (hnd [.label,.vertex,.row,.width,.col,.scratch,.table,.temp',.bit] (by decide)) I)
    (fun _ _ hx hy => askTicks_le I hx hy)
    (steady_holds (by simp [tableReady,hr'])) (ids (Exec.core I)) hl hv w hw' (p := 0)
    (a := 0) le_rfl (by omega) (s := s2') (by simp [s2',s2,s1',s1, *])
    (by simp [s2',s2,s1',s1, *]) (by simp [s2',s2,s1',s1, *])
    (by simp [s2',s2,s1',s1, *]) (by simp [s2',s2,s1',s1, *])
    (by simp [s2',s2,s1',s1, *]) (by simp [s2',s2,s1',s1, *])
    (by simp [s2',s2,s1',s1, *]) (by simp [s2',s2,s1',s1, *])
    (by simp [s2',s2,s1',s1, *])
    (tready.of_agree (by simp [tableReady,s2',s2,s1',s1,hr']))
  let e3 := lowScan (fun d => tableAt I ((ids (Exec.core I)).getD d 0) v) w 0 0
  let s3 := s2'[r .word ↦ []][r .word' ↦ ulist w.reverse ++ s2' (r .word')]
    [r .pos ↦ unary (0 + w.length)][r .low ↦ unary e3]
  have d3 := dropAll_eq (A := r .pos) (unary (0 + w.length)) (s := s3) (by simp [s3,hr'])
  let s3' := s3[r .pos ↦ []]
  -- restore the word
  have t4 := transferAll_runs (A := r .word') (B := r .word) (T := r .temp) (by simp [hr'])
    (by simp [hr']) (by simp [hr']) w.reverse (s := s3') (by simp [s3',s3,s2',s2,s1',s1, *])
    (by simp [s3',s3,s2',s2,s1',s1, *])
  let s4 := s3'[r .word' ↦ []][r .word ↦ ulist w.reverse.reverse ++ s3' (r .word)]
  -- the type number
  have f5 := typeFlow_runs (E := r .eq) (B := r .back) (L := r .low) (L' := r .low')
    (M := r .size) (N := r .num) (T := r .temp)
    (hnd [.eq,.back,.low,.low',.size,.num,.temp] (by decide)) (s := s4) (e := e1) (b := e2)
    (l := e3) (m := (Exec.core I).length) (by simp [s4,s3',s3,s2',s2,s1',s1, *])
    (by simp [s4,s3',s3,s2',s2,s1',s1, *]) (by simp [s4,s3',s3,s2',s2,s1',s1, *])
    (by simp [s4,s3',s3,s2',s2,s1',s1, *]) (by simp [s4,s3',s3,s2',s2,s1',s1, *])
    (by simp [s4,s3',s3,s2',s2,s1',s1, *]) (by simp [s4,s3',s3,s2',s2,s1',s1, *])
  have he1 : e1 ≤ (Exec.core I).length := by
    have := lowScan_lt (fun d => decide ((ids (Exec.core I)).getD d 0 = v)) w (p := 0) le_rfl
    omega
  have he2 : e2 ≤ (Exec.core I).length := by
    have := lowScan_lt (fun d => tableAt I v ((ids (Exec.core I)).getD d 0)) w.reverse (p := 0) le_rfl
    simp only [List.length_reverse] at this
    omega
  have he3 : e3 ≤ (Exec.core I).length := by
    have := lowScan_lt (fun d => tableAt I ((ids (Exec.core I)).getD d 0) v) w (p := 0) le_rfl
    omega
  have ht := typeVal_lt he1 he2 he3
  let s5 := s4[r .eq ↦ []][r .back ↦ []][r .low ↦ []][r .num ↦ unary (digitType I w v)]
  -- the census entry
  have b6 := bumpFlow_exact (Cn := r .census) (Cn' := r .census') (N := r .num) (N' := r .num')
    (T := r .temp) (hnd [.census,.census',.num,.num',.temp] (by decide)) L (digitType I w v)
    (by rw [hL]; exact ht) (s := s5) (by simp [s5,s4,s3',s3,s2',s2,s1',s1, *])
    (by simp [s5,s4,s3',s3,s2',s2,s1',s1, *]) (by simp [s5,s4,s3',s3,s2',s2,s1',s1, *])
    (by simp [s5,s4,s3',s3,s2',s2,s1',s1, *]) (by simp [s5,s4,s3',s3,s2',s2,s1',s1, *])
  let s6 := s5[r .census ↦ ulist (bump L (digitType I w v))][r .num ↦ []]
  have p7 := put_runs (r .vertex) true s6
  have bumpBound := seekTicks_le L (digitType I w v)
  refine (p1.seq ((Metered.fixed d1).seq (p2.seq ((Metered.fixed d2).seq (p3.seq
    ((Metered.fixed d3).seq ((Metered.fixed t4).seq (f5.seq (Metered.fixed (b6.seq p7))))))))))
    |>.congr ?_ ?_ ?_
  · clear p1 d1 p2 d2 p3 d3 t4 f5 b6 p7
    simp only [s6,s5,s4,s3',s3,s2',s2,s1',s1]
    have us : unary (v+1) = true :: unary v := unary_succ v
    funext k
    chain_at k [r .vertex,r .census,r .num,r .low,r .back,r .eq,r .pos,r .word',r .word]
  · simp only [labelTicks,length_unary,Nat.zero_add,e1,e2,e3]
    <;> omega
  · have ht' : digitType I w v < types (Exec.core I).length := ht
    have c1 : (w.reverse.map fun a => 2*a+4).sum ≤ w.reverse.length * (2*(Exec.core I).length+4) :=
      sum_map_le (fun a ha => by have := hw a (List.mem_reverse.mp ha); omega)
    have c2 : e3*(2*(Exec.core I).length+3+1) ≤
        (Exec.core I).length*(2*(Exec.core I).length+3+1) := Nat.mul_le_mul_right _ he3
    have c3 : digitType I w v * (2*L.sum+3+1) ≤ types (Exec.core I).length * (2*I.n+3+1) :=
      Nat.mul_le_mul ht'.le (by omega)
    simp only [labelCost,hlen,hm,List.length_reverse,Nat.zero_add,length_unary] at c1 ⊢
    omega

end Step

/-! ### Digit words, orders and partial censuses -/

theorem getD_ids {I : Input} (cs : List (Vertex I)) {d : ℕ} (hd : d < cs.length) :
    (ids cs).getD d 0 = cs[d].id.val := by
  simp [ids,hd]

theorem lowScan_pick {I : Input} (cs : List (Vertex I)) (f : ℕ → Bool) (w : List ℕ)
    (hw : ∀ d ∈ w, d < cs.length) (p acc : ℕ) :
    lowScan (fun d => f ((ids cs).getD d 0)) w p acc =
      lowScan (fun y => f y.id.val) (pick cs w) p acc := by
  induction w generalizing p acc with
  | nil => rfl
  | cons d w ih =>
    have hd := hw d (by simp)
    rw [pick_cons cs d w hd]
    simp only [lowScan,getD_ids cs hd]
    exact ih (fun e he => hw e (by simp [he])) _ _

theorem tableAt_vertex {I : Input} (y x : Vertex I) :
    tableAt I y.id.val x.id.val = decide (y < x) := by
  have e : (y < x) ↔ I.ltTable y.id x.id = true := Iff.rfl
  rw [Bool.eq_iff_iff,decide_eq_true_iff,e]
  simp [tableAt]

theorem eq_vertex {I : Input} (y : Vertex I) {v : ℕ} (hv : v < I.n) :
    decide (y.id.val = v) = decide (y = labels I ⟨v,hv⟩) := by
  cases y with
  | mk i => simp [labels,Fin.ext_iff]

/-- The digit scans give the type number of the vertex labelled `v` relative to
the order that the word `w` names. -/
theorem digitType_eq {I : Input} {w : List ℕ} (hw : ∀ d ∈ w, d < (Exec.core I).length)
    (hm : w.length = (Exec.core I).length) (hnd : w.Nodup) {v : ℕ} (hv : v < I.n) :
    digitType I w v = typeNum (pick (Exec.core I) w) (labels I ⟨v,hv⟩) := by
  have ho : (pick (Exec.core I) w).Nodup := pick_nodup _ (core_nodup I) hnd
  have hlen : (pick (Exec.core I) w).length = (Exec.core I).length :=
    (length_pick _ hw).trans hm
  have hwr : ∀ d ∈ w.reverse, d < (Exec.core I).length := fun d hd => hw d (List.mem_reverse.mp hd)
  have f1 : (fun y : Vertex I => decide (y.id.val = v)) =
      fun y => decide (y = labels I ⟨v,hv⟩) := funext fun y => eq_vertex y hv
  have f2 : (fun y : Vertex I => tableAt I v y.id.val) =
      fun y => decide (labels I ⟨v,hv⟩ < y) := funext fun y => tableAt_vertex (labels I ⟨v,hv⟩) y
  have f3 : (fun y : Vertex I => tableAt I y.id.val v) =
      fun y => decide (y < labels I ⟨v,hv⟩) := funext fun y => tableAt_vertex y (labels I ⟨v,hv⟩)
  have e1 : lowScan (fun d => decide ((ids (Exec.core I)).getD d 0 = v)) w 0 0 =
      lowScan (fun y => decide (y = labels I ⟨v,hv⟩)) (pick (Exec.core I) w) 0 0 := by
    rw [← f1]
    exact lowScan_pick _ (fun u => decide (u = v)) w hw 0 0
  have e2 : lowScan (fun d => tableAt I v ((ids (Exec.core I)).getD d 0)) w.reverse 0 0 =
      lowScan (fun y => decide (labels I ⟨v,hv⟩ < y)) (pick (Exec.core I) w).reverse 0 0 := by
    rw [← f2,pick,← List.filterMap_reverse,← pick]
    exact lowScan_pick _ (fun u => tableAt I v u) w.reverse hwr 0 0
  have e3 : lowScan (fun d => tableAt I ((ids (Exec.core I)).getD d 0) v) w 0 0 =
      lowScan (fun y => decide (y < labels I ⟨v,hv⟩)) (pick (Exec.core I) w) 0 0 := by
    rw [← f3]
    exact lowScan_pick _ (fun u => tableAt I u v) w hw 0 0
  rw [typeNum_scans ho,hlen,digitType,e1,e2,e3]

/-- The census of the first `j` labels. -/
def partialCensus {I : Input} (o : List (Vertex I)) (T j : ℕ) : List ℕ :=
  ((vertices I).take j).foldl (fun L x => bump L (typeNum o x)) (List.replicate T 0)

theorem length_partialCensus {I : Input} (o : List (Vertex I)) (T j : ℕ) :
    (partialCensus o T j).length = T := by
  rw [partialCensus,foldl_bump_length,List.length_replicate]

theorem partialCensus_succ {I : Input} (o : List (Vertex I)) (T : ℕ) {j : ℕ} (hj : j < I.n) :
    partialCensus o T (j+1) = bump (partialCensus o T j) (typeNum o (labels I ⟨j,hj⟩)) := by
  have hl : j < (vertices I).length := by simpa [vertices] using hj
  have hx : (vertices I)[j] = labels I ⟨j,hj⟩ := by simp [vertices]
  rw [partialCensus,List.take_add_one,List.getElem?_eq_getElem hl,Option.toList_some,
    List.foldl_append,hx]
  rfl

theorem partialCensus_all {I : Input} (o : List (Vertex I)) (T : ℕ) :
    partialCensus o T I.n = census o T (vertices I) := by
  rw [partialCensus,List.take_of_length_le (by simp [vertices])]
  rfl

theorem sum_partialCensus {I : Input} (o : List (Vertex I)) {j : ℕ} (hj : j ≤ I.n) :
    (partialCensus o (types o.length) j).sum = j := by
  induction j with
  | zero => simp [partialCensus]
  | succ j ih =>
    have hb : typeNum o (labels I ⟨j,by omega⟩) < (partialCensus o (types o.length) j).length := by
      rw [length_partialCensus]
      exact typeNum_lt o _
    rw [partialCensus_succ o _ (by omega),sum_bump hb,ih (by omega)]

theorem types_eq (m : ℕ) : typeVal m 0 m m + 1 = types m := by
  simp only [typeVal,↓reduceIte,types]
  ring

/-! ### The census of one order -/

section Census

variable (r : Reg → K)

/-- Put the list of `types m` zero counts on `census`, with `m` on `size`. The
number of types is one more than the type number of the outsider whose
endpoints are both `m`. -/
def initCensus : Flow K :=
  .seq (copyAll (r .size) (r .back) (r .temp)) (.seq (copyAll (r .size) (r .low) (r .temp))
    (.seq (typeFlow (r .eq) (r .back) (r .low) (r .low') (r .size) (r .num) (r .temp))
    (.seq (put (r .num) true) (.seq (times (r .num) (r .num') (put (r .census) false))
      (dropAll (r .num))))))

/-- The census of the order whose digit word is on `word`: one census step per label. -/
def censusFlow : Flow K :=
  .seq (initCensus r) (.seq (copyAll (r .width) (r .count) (r .temp))
    (.seq (.loop (popCode (r .count)) (labelStep r)) (dropAll (r .vertex))))

theorem Ready.update (hr : Function.Injective r) {I : Input} {w : List ℕ} {s : Store K}
    (hs : Ready r I w s) {x : Reg} (hx : x ∈ [Reg.census,.vertex,.count,.bit]) (v : List Bool) :
    Ready r I w (s[r x ↦ v]) := by
  have hne : ∀ y ∈ [Reg.core,.width,.table,.word,.size] ++ scratch, r y ≠ r x := by
    intro y hy e
    rw [hr e] at hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> simp [scratch] at hy
  refine ⟨?_,?_,?_,?_,?_,fun y hy => ?_⟩
  · rw [Function.update_of_ne (hne _ (by simp))]; exact hs.core
  · rw [Function.update_of_ne (hne _ (by simp))]; exact hs.width
  · rw [Function.update_of_ne (hne _ (by simp))]; exact hs.table
  · rw [Function.update_of_ne (hne _ (by simp))]; exact hs.word
  · rw [Function.update_of_ne (hne _ (by simp))]; exact hs.size
  · rw [Function.update_of_ne (hne _ (by simp [hy]))]; exact hs.empty y hy

/-- A bound on the initialization for an order of length `m` with `T` types. -/
def initCost (m T : ℕ) : ℕ := 2*(2*m+2) + (5*m + m*(2*m+3+1) + 8) + 1 + (T*(1+1)+T+2) + (T+1)

theorem initCensus_runs (hr : Function.Injective r) {I : Input} {w : List ℕ} {s : Store K}
    (hs : Ready r I w s) (hC : s (r .census) = []) :
    Runs (initCensus r) s
      (s[r .census ↦ ulist (List.replicate (types (Exec.core I).length) 0)])
      (initCost (Exec.core I).length (types (Exec.core I).length)) := by
  have hr' : ∀ a b, r a = r b ↔ a = b := fun a b => hr.eq_iff
  have z_back := hs.empty .back (by decide)
  have z_low := hs.empty .low (by decide)
  have z_eq := hs.empty .eq (by decide)
  have z_low' := hs.empty .low' (by decide)
  have z_num := hs.empty .num (by decide)
  have z_num' := hs.empty .num' (by decide)
  have z_temp := hs.empty .temp (by decide)
  have h_size := hs.size
  have c1 := copyAll_runs (X := r .size) (Y := r .back) (T := r .temp) (by simp [hr'])
    (by simp [hr']) (by simp [hr']) (s := s) z_temp
  rw [h_size,z_back,reverse_unary,List.append_nil,length_unary] at c1
  let s1 := s[r .back ↦ unary (Exec.core I).length]
  have c2 := copyAll_runs (X := r .size) (Y := r .low) (T := r .temp) (by simp [hr'])
    (by simp [hr']) (by simp [hr']) (s := s1) (by simp [s1, *])
  have e2 : s1 (r .size) = unary (Exec.core I).length := by simp [s1, *]
  have e2' : s1 (r .low) = [] := by simp [s1, *]
  rw [e2,e2',reverse_unary,List.append_nil,length_unary] at c2
  let s2 := s1[r .low ↦ unary (Exec.core I).length]
  have f3 := typeFlow_runs (E := r .eq) (B := r .back) (L := r .low) (L' := r .low')
    (M := r .size) (N := r .num) (T := r .temp)
    ((List.nodup_map_iff hr).mpr (by decide : [Reg.eq,.back,.low,.low',.size,.num,.temp].Nodup))
    (s := s2) (e := 0) (b := (Exec.core I).length) (l := (Exec.core I).length)
    (m := (Exec.core I).length) (by simp [s2,s1, *]) (by simp [s2,s1, *]) (by simp [s2,s1, *])
    (by simp [s2,s1, *]) (by simp [s2,s1, *]) (by simp [s2,s1, *]) (by simp [s2,s1, *])
  let s3 := s2[r .eq ↦ []][r .back ↦ []][r .low ↦ []]
    [r .num ↦ unary (typeVal (Exec.core I).length 0 (Exec.core I).length (Exec.core I).length)]
  have p4 := put_runs (r .num) true s3
  have e4 : true :: s3 (r .num) = unary (types (Exec.core I).length) := by
    simp [s3,← types_eq (Exec.core I).length,unary_succ]
  rw [e4] at p4
  let S : ℕ → Store K := fun j => s3[r .census ↦ List.replicate j false]
  have body : ∀ j < types (Exec.core I).length, Runs (put (r .census) false) (S j) (S (j+1)) 1 := by
    intro j _
    refine (put_runs (r .census) false (S j)).congr ?_ rfl
    simp only [S,Function.update_self,Function.update_idem,List.replicate_succ]
  have av : ∀ Z, r .census ≠ Z → (put (r .census) false).Avoids Z := fun Z h => by
    simp [put,Flow.Avoids,Code.avoids,h]
  have t5 := times_const (I := r .num) (I' := r .num') (by simp [hr']) (av _ (by simp [hr']))
    (av _ (by simp [hr'])) (types (Exec.core I).length) S 1 body
  have s0 : (S 0)[r .num ↦ unary (types (Exec.core I).length)][r .num' ↦ []] =
      s3[r .num ↦ unary (types (Exec.core I).length)] := by
    clear t5 body p4 f3 c1 c2
    simp only [S,s3,s2,s1,List.replicate_zero]
    funext k
    chain_at k [r .num',r .num,r .census,r .low,r .back,r .eq]
  rw [s0] at t5
  have d6 := dropAll_eq (A := r .num) (unary (types (Exec.core I).length))
    (s := (S (types (Exec.core I).length))[r .num ↦ unary (types (Exec.core I).length)]
      [r .num' ↦ []]) (by simp [hr'])
  refine (c1.seq (c2.seq (f3.run.seq (p4.seq (t5.seq d6))))).congr ?_ ?_
  · clear t5 body p4 f3 c1 c2 d6 s0
    rw [ulist_replicate_zero]
    simp only [S,s3,s2,s1]
    funext k
    chain_at k [r .num',r .num,r .census,r .low,r .back,r .eq]
  · simp only [initCost,length_unary,typeTicks,↓reduceIte]
    omega

/-- A bound on the census of an order of length `m` whose label numbers sum to
`S`, with `n` labels and `T` types. -/
def censusCost (m S n T : ℕ) : ℕ :=
  initCost m T + (2*n+2) + (n*(labelCost m S n T + 1) + 1) + (n+1)

def visitTicks (I : Input) (w : List ℕ) (j : ℕ) :=
  labelTicks I w j (partialCensus (pick (Exec.core I) w) (types (Exec.core I).length) j)

def censusTicks (I : Input) (w : List ℕ) :=
  let m := (Exec.core I).length
  initCost m (types m) + ((2*I.n+2) +
    (((∑ j ∈ Finset.range I.n, visitTicks I w j + 1) + 1) + (I.n+1)))

/-- The census flow leaves on `census` the number of vertices of each type relative
to the order that the word names, which `census_tally` identifies with the
evaluator's tally for that order, and restores every other stack. -/
theorem censusFlow_metered (hr : Function.Injective r) {I : Input} {w : List ℕ}
    (hw : ∀ d ∈ w, d < (Exec.core I).length) (hm : w.length = (Exec.core I).length)
    (hnd : w.Nodup) {s : Store K} (hs : Ready r I w s) (hV : s (r .vertex) = [])
    (hC : s (r .census) = []) (hc : s (r .count) = []) :
    Metered (censusFlow r) s
      (s[r .census ↦ ulist (census (pick (Exec.core I) w) (types (Exec.core I).length)
        (vertices I))])
      (censusTicks I w) (censusCost (Exec.core I).length (ids (Exec.core I)).sum I.n
        (types (Exec.core I).length)) := by
  have hr' : ∀ a b, r a = r b ↔ a = b := fun a b => hr.eq_iff
  have z_temp := hs.empty .temp (by decide)
  have h_width := hs.width
  have hoT : types (pick (Exec.core I) w).length = types (Exec.core I).length := by
    rw [length_pick _ hw,hm]
  have i1 := initCensus_runs r hr hs hC
  let s1 := s[r .census ↦ ulist (List.replicate (types (Exec.core I).length) 0)]
  have c2 := copyAll_runs (X := r .width) (Y := r .count) (T := r .temp) (by simp [hr'])
    (by simp [hr']) (by simp [hr']) (s := s1) (by simp [s1, *])
  have e2 : s1 (r .width) = unary I.n := by simp [s1, *]
  have e2' : s1 (r .count) = [] := by simp [s1, *]
  rw [e2,e2',reverse_unary,List.append_nil,length_unary] at c2
  -- one census step per label
  let P : ℕ → Store K := fun j =>
    s[r .census ↦ ulist (partialCensus (pick (Exec.core I) w) (types (Exec.core I).length) j)]
      [r .vertex ↦ unary j][r .count ↦ unary (I.n - j)]
  let Q : ℕ → Store K := fun j =>
    s[r .census ↦ ulist (partialCensus (pick (Exec.core I) w) (types (Exec.core I).length) j)]
      [r .vertex ↦ unary j][r .count ↦ unary (I.n - j - 1)]
  have go : ∀ j < I.n, execute (popCode (r .count)) (P j) = (some true,Q j) := by
    intro j hj
    obtain ⟨c,hc⟩ : ∃ c, I.n - j = c + 1 := ⟨I.n - j - 1,by omega⟩
    simp [popCode,execute,P,Q,hc,unary_succ]
  have body : ∀ j < I.n, Metered (labelStep r) (Q j) (P (j+1))
      (visitTicks I w j)
      (labelCost (Exec.core I).length (ids (Exec.core I)).sum I.n
        (types (Exec.core I).length)) := by
    intro j hj
    have hQ : Ready r I w (Q j) :=
      ((hs.update r hr (x := .census) (by simp) _).update r hr (x := .vertex) (by simp) _).update r hr
        (x := .count) (by simp) _
    have hL := length_partialCensus (pick (Exec.core I) w) (types (Exec.core I).length) j
    have hLs := sum_partialCensus (pick (Exec.core I) w) (j := j) hj.le
    rw [hoT] at hLs
    have st := labelStep_runs r hr hw hm hj hL (by omega) hQ (by simp [Q, *]) (by simp [Q, *])
    refine st.congr ?_ rfl le_rfl
    rw [digitType_eq hw hm hnd hj,← partialCensus_succ _ _ hj]
    have e : I.n - j - 1 = I.n - (j+1) := by omega
    clear st
    simp only [Q,P,e]
    funext k
    chain_at k [r .vertex,r .census,r .count]
  have stop : execute (popCode (r .count)) (P I.n) = (some false,P I.n) := by
    simp [popCode,execute,P]
  have l3 := Metered.loop_of I.n P Q (visitTicks I w) go body stop
  have s0 : P 0 = s1[r .count ↦ unary I.n] := by
    clear l3 body go stop
    simp only [P,s1,partialCensus,List.take_zero,List.foldl_nil,Nat.sub_zero,unary_zero]
    funext k
    chain_at k [r .count,r .vertex,r .census]
  rw [s0] at l3
  have d4 := dropAll_eq (A := r .vertex) (unary I.n) (s := P I.n) (by simp [P, *])
  rw [length_unary] at d4
  refine ((Metered.fixed i1).seq ((Metered.fixed c2).seq (l3.seq (Metered.fixed d4)))).congr
    ?_ rfl ?_
  · clear i1 c2 l3 d4 body go stop s0
    rw [← partialCensus_all]
    simp only [P,Nat.sub_self,unary_zero]
    funext k
    chain_at k [r .vertex,r .count,r .census]
  · simp only [censusCost]
    omega

theorem censusFlow_runs (hr : Function.Injective r) {I : Input} {w : List ℕ}
    (hw : ∀ d ∈ w, d < (Exec.core I).length) (hm : w.length = (Exec.core I).length)
    (hnd : w.Nodup) {s : Store K} (hs : Ready r I w s) (hV : s (r .vertex) = [])
    (hC : s (r .census) = []) (hc : s (r .count) = []) :
    RunsLE (censusFlow r) s
      (s[r .census ↦ ulist (census (pick (Exec.core I) w) (types (Exec.core I).length)
        (vertices I))])
      (censusCost (Exec.core I).length (ids (Exec.core I)).sum I.n
        (types (Exec.core I).length)) :=
  (censusFlow_metered r hr hw hm hnd hs hV hC hc).bounded

end Census

end HasseCounting.Stack.Census
