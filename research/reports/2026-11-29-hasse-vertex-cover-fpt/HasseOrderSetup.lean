import HasseCoverFlow

/-! The start of the order sweep, laid down from the core list. The core
label numbers lie on one stack as a unary list of `h` entries. A counting
transfer measures `h` in unary and keeps it, since the census flow takes
`h` as its size. The sweep starts from the digit bound
`h - 1` and the tuple of `h` digits `h - 1`, which is the last tuple in
rank order (`start_tuple`). `coverSetup_runs` runs the greedy cover and
this setup from the encoded input. -/
namespace HasseCounting.Stack

theorem sum_map_affine (l : List ℕ) (a b : ℕ) :
    (l.map fun x => a*x+b).sum = a*l.sum + b*l.length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons,List.sum_cons,ih,List.length_cons]
    ring

variable {K : Type} [DecidableEq K]

local notation:max s "[" k " ↦ " v "]" => Function.update s k v

/-- Move every element of the list on `A` onto `B`, reversing their order,
and push one true bit onto `H` per element. -/
def countAll (A B T H : K) : Flow K := .loop (peekCode A) (.seq (transferRun A B T) (put H true))

theorem countAll_runs {A B T H : K} (h : [A,B,T,H].Nodup) (l : List ℕ) {s : Store K}
    (hA : s A = ulist l) (hT : s T = []) :
    Runs (countAll A B T H) s (s[A ↦ []][B ↦ ulist l.reverse ++ s B][H ↦ unary l.length ++ s H])
      ((l.map fun a => 2*a+5).sum + 1) := by
  have h' := h
  nodup_ne h'
  induction l generalizing s with
  | nil =>
    refine (Runs.exit (t := s) (by simp [peekCode,execute,hA])).congr ?_ (by simp)
    funext k
    chain_at k [H,B,A]
  | cons a l ih =>
    have e : execute (peekCode A) s = (some true,s) := by
      cases a with
      | zero => simp [peekCode,execute,hA]
      | succ a => simp [peekCode,execute,hA,unary_succ]
    have t := transferRun_runs (A := A) (B := B) (T := T) (by assumption) (by assumption)
      (by assumption) (s := s) (a := a) (r := ulist l) (by simpa using hA) hT
    have p := put_runs H true (s[A ↦ ulist l][B ↦ unary a ++ false :: s B])
    have g := ih (s := (s[A ↦ ulist l][B ↦ unary a ++ false :: s B])[H ↦
        true :: (s[A ↦ ulist l][B ↦ unary a ++ false :: s B]) H])
      (by simp [*]) (by simp [*])
    refine (Runs.again e (t.seq p) g).congr ?_ (by simp; omega)
    funext k
    simp only [Function.update_apply]
    split_ifs <;> simp_all [ulist_append,unary_succ]

end HasseCounting.Stack

namespace HasseCounting.Stack.Odometer
open HasseVertexCoverFPT

/-- The first tuple that the order sweep visits. -/
theorem start_tuple (h : ℕ) : unrank h h (h^h - 1) = List.replicate h (h-1) := by
  rcases Nat.eq_zero_or_pos h with e | e
  · subst e
    rfl
  · exact unrank_last e h

variable {K : Type} [DecidableEq K]

local notation:max s "[" k " ↦ " v "]" => Function.update s k v

/-- Lay down the start of the order sweep for the list on `C`: the digit
bound `h - 1` on `B` and the tuple of `h` digits `h - 1` on `D`, where `h`
is the length of the list. The length stays on `H` in unary, and the list
on `C` is restored. -/
def setupFlow (C C' D B H H' T : K) : Flow K :=
  .seq (countAll C C' T H) (.seq (transferAll C' C T)
    (.seq (copyAll H B T) (.seq (drop B) (times H H' (.seq (put D false) (copyAll B D T))))))

/-- A bound on the setup for a list of `h` entries with sum `S`. -/
def setupCost (S h : ℕ) : ℕ :=
  (2*S+5*h+1) + ((2*S+4*h+1) + ((2*h+2) + (1 + (h*((1 + (2*h+2))+1)+h+2))))

/-- Setup copies the truncated bound, including when the word is empty. -/
def setupTicks (S h : ℕ) :=
  (2*S+5*h+1) + ((2*S+4*h+1) + ((2*h+2) + (1 + (h*((1 + (2*(h-1)+2))+1)+h+2))))

theorem setupTicks_le (S h : ℕ) : setupTicks S h ≤ setupCost S h := by
  unfold setupTicks setupCost
  have := Nat.mul_le_mul_left h
    (show 1 + (2*(h-1)+2) + 1 ≤ 1 + (2*h+2) + 1 by omega)
  omega

theorem setupFlow_exact {C C' D B H H' T : K} (h : [C,C',D,B,H,H',T].Nodup) (l : List ℕ)
    {s : Store K} (hC : s C = ulist l) (hC' : s C' = []) (hD : s D = []) (hB : s B = [])
    (hH : s H = []) (hH' : s H' = []) (hT : s T = []) :
    Runs (setupFlow C C' D B H H' T) s
      (s[D ↦ ulist (List.replicate l.length (l.length-1))][B ↦ unary (l.length-1)]
        [H ↦ unary l.length])
      (setupTicks l.sum l.length) := by
  have h' := h
  nodup_ne h'
  have c1 := countAll_runs (A := C) (B := C') (T := T) (H := H) (by nodup_intro) l hC hT
  rw [hC',hH,List.append_nil,List.append_nil] at c1
  let s1 := s[C ↦ []][C' ↦ ulist l.reverse][H ↦ unary l.length]
  have c2 := transferAll_runs (A := C') (B := C) (T := T) (by assumption) (by assumption)
    (by assumption) l.reverse (s := s1) (by simp [*, s1]) (by simp [*, s1])
  have e2 : s1[C' ↦ []][C ↦ ulist l.reverse.reverse ++ s1 C] = s[H ↦ unary l.length] := by
    simp only [s1,List.reverse_reverse]
    funext k
    chain_at k [C,C',H]
  rw [e2] at c2
  let s2 := s[H ↦ unary l.length]
  have c3 := copyAll_runs (X := H) (Y := B) (T := T) (by assumption) (by assumption)
    (by assumption) (s := s2) (by simp [*, s2])
  have e3 : s2 H = unary l.length := by simp [s2]
  have e3' : s2 B = [] := by simp [*, s2]
  rw [e3,e3',reverse_unary,List.append_nil,length_unary] at c3
  let s3 := s2[B ↦ unary l.length]
  have c4 := drop_runs B s3
  have e4 : (s3 B).tail = unary (l.length-1) := by simp [s3,unary,List.tail_replicate]
  rw [e4] at c4
  let S : ℕ → Store K := fun j =>
    s[B ↦ unary (l.length-1)][D ↦ ulist (List.replicate j (l.length-1))]
  have body : ∀ j < l.length, Runs (.seq (put D false) (copyAll B D T)) (S j) (S (j+1))
      (1 + (2*(l.length-1)+2)) := by
    intro j _
    have p := put_runs D false (S j)
    have c := copyAll_runs (X := B) (Y := D) (T := T) (by assumption) (by assumption)
      (by assumption) (s := (S j)[D ↦ false :: S j D]) (by simp [*, S])
    refine (p.seq c).congr ?_ (by simp [*, S])
    simp only [S]
    simp [*, List.replicate_succ]
  have av : ∀ Z, D ≠ Z → B ≠ Z → T ≠ Z → (Flow.seq (put D false) (copyAll B D T)).Avoids Z :=
    fun Z hD hB hT => by
      simp [put,copyAll,forkAll,moveAll,forkCode,allCode,Flow.Avoids,Code.avoids,hD,hB,hT]
  have c5 := times_const (I := H) (I' := H') (by assumption)
    (av _ (by assumption) (by assumption) (by assumption))
    (av _ (by assumption) (by assumption) (by assumption)) l.length S _ body
  have e5 : (S 0)[H ↦ unary l.length][H' ↦ []] = s3[B ↦ unary (l.length-1)] := by
    simp only [S,s3,s2,List.replicate_zero,ulist_nil]
    funext k
    chain_at k [H',H,D,B]
  rw [e5] at c5
  refine (c1.seq (c2.seq (c3.seq (c4.seq c5)))).congr ?_ ?_
  · simp only [S]
    funext k
    chain_at k [H,H',D,B]
  · have a1 := sum_map_affine l 2 5
    have a2 := sum_map_affine l.reverse 2 4
    rw [List.sum_reverse,List.length_reverse] at a2
    rw [setupTicks,a1,a2]

theorem setupFlow_runs {C C' D B H H' T : K} (h : [C,C',D,B,H,H',T].Nodup) (l : List ℕ)
    {s : Store K} (hC : s C = ulist l) (hC' : s C' = []) (hD : s D = []) (hB : s B = [])
    (hH : s H = []) (hH' : s H' = []) (hT : s T = []) :
    RunsLE (setupFlow C C' D B H H' T) s
      (s[D ↦ ulist (List.replicate l.length (l.length-1))][B ↦ unary (l.length-1)]
        [H ↦ unary l.length])
      (setupCost l.sum l.length) :=
  (setupFlow_exact h l hC hC' hD hB hH hH' hT).le (setupTicks_le _ _)

/-- The greedy cover followed by the setup of the order sweep, from the
encoded input. The setup borrows two scratch stacks of the cover and leaves
the length of the core on `H`. -/
theorem coverSetup_metered {r : Cover.Reg → K} (hr : Function.Injective r) {I : Input}
    {s : Store K} (hs : Cover.Ready r I s) (hC : s (r .counts) = []) (hI : s (r .iC) = [])
    (hJ : s (r .jC) = []) (hV : s (r .vC) = []) (hF : s (r .flag) = [])
    (hK : s (r .core) = []) {D B H H' : K} (h : [r .core,r .counts',D,B,H,H',r .temp].Nodup)
    (hD : s D = []) (hB : s B = []) (hH : s H = []) (hH' : s H' = []) :
    Metered (.seq (Cover.coverFlow r) (setupFlow (r .core) (r .counts') D B H H' (r .temp))) s
      (s[r .core ↦ ulist (ids (Exec.core I))]
        [D ↦ ulist (List.replicate (Exec.core I).length ((Exec.core I).length-1))]
        [B ↦ unary ((Exec.core I).length-1)][H ↦ unary (Exec.core I).length])
      (Cover.coverTicks I + setupTicks (ids (Exec.core I)).sum (Exec.core I).length)
      (Cover.coverCost I.n + setupCost (ids (Exec.core I)).sum (Exec.core I).length) := by
  have h' := h
  nodup_ne h'
  have c := Cover.coverFlow_metered r hr hs hC hI hJ hV hF hK
  have hl : (ids (Exec.core I)).length = (Exec.core I).length := List.length_map ..
  have st := setupFlow_exact (C := r .core) (C' := r .counts') (D := D) (B := B) (H := H) (H' := H')
    (T := r .temp) h (ids (Exec.core I)) (s := s[r .core ↦ ulist (ids (Exec.core I))]) (by simp)
    (by simp [*, hs.empty .counts' (by decide)]) (by simp [*]) (by simp [*]) (by simp [*])
    (by simp [*]) (by simp [*, hs.empty .temp (by decide)])
  rw [hl] at st
  exact c.seq ⟨st, setupTicks_le _ _⟩

theorem coverSetup_runs {r : Cover.Reg → K} (hr : Function.Injective r) {I : Input}
    {s : Store K} (hs : Cover.Ready r I s) (hC : s (r .counts) = []) (hI : s (r .iC) = [])
    (hJ : s (r .jC) = []) (hV : s (r .vC) = []) (hF : s (r .flag) = [])
    (hK : s (r .core) = []) {D B H H' : K} (h : [r .core,r .counts',D,B,H,H',r .temp].Nodup)
    (hD : s D = []) (hB : s B = []) (hH : s H = []) (hH' : s H' = []) :
    RunsLE (.seq (Cover.coverFlow r) (setupFlow (r .core) (r .counts') D B H H' (r .temp))) s
      (s[r .core ↦ ulist (ids (Exec.core I))]
        [D ↦ ulist (List.replicate (Exec.core I).length ((Exec.core I).length-1))]
        [B ↦ unary ((Exec.core I).length-1)][H ↦ unary (Exec.core I).length])
      (Cover.coverCost I.n + setupCost (ids (Exec.core I)).sum (Exec.core I).length) :=
  (coverSetup_metered hr hs hC hI hJ hV hF hK h hD hB hH hH').bounded

end HasseCounting.Stack.Odometer
