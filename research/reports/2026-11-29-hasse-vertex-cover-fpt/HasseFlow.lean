import HasseUniform
import HasseMount

/-! Structured control for one finite controller. A flow is built from
single transitions, sequencing, branching on one transition, loops whose
test is one transition, and calls of routines with their own labels.
Compiling a flow gives one finite label type and a code tree per label.
A big-step run with `n` charged transitions becomes a trace of exactly `n`
transitions in any program that contains the compiled code. A flow on the
ports compiles to a body for the input and output protocol. -/
namespace HasseCounting.Stack

open Lean Elab Tactic Meta in
/-- Add the symmetric form of every hypothesis `a ≠ b` in the context, so that
the simplifier can rewrite equalities of stack names in either order. -/
elab "add_symm_ne" : tactic => withMainContext do
  let mut g ← getMainGoal
  for ldecl in (← getLCtx) do
    if ldecl.isImplementationDetail then continue
    let ty ← whnfR (← instantiateMVars ldecl.type)
    let some p := ty.not? | continue
    let some (_, a, b) := p.eq? | continue
    let pf ← mkAppM ``Ne.symm #[ldecl.toExpr]
    let t ← mkAppM ``Ne #[b, a]
    let (_, g') ← (← g.assert `hsymm t pf).intro1P
    g := g'
  replaceMainGoal [g]

/-- Unpack `h : [A,B,...].Nodup` into every distinctness hypothesis, both ways round. -/
macro "nodup_ne " h:ident : tactic =>
  `(tactic| (simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or,
      or_false,and_true,not_false_eq_true] at $h:ident; casesm* _ ∧ _; add_symm_ne))

/-- Prove `[A,B,...].Nodup` from distinctness hypotheses in context. -/
macro "nodup_intro" : tactic =>
  `(tactic| ((simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or,
      or_false,and_true,not_false_eq_true]; repeat' constructor) <;> assumption))

/-- Prove that two update chains agree at the stack `k`, by cases on whether `k`
is one of the listed stacks. Each case is one call of the simplifier, so the
cost grows linearly with the number of stacks in the context. -/
syntax "chain_at " ident " [" term,* "]" : tactic
macro_rules
  | `(tactic| chain_at $_k []) => `(tactic| simp [Function.update_apply, *])
  | `(tactic| chain_at $k [$x:term]) =>
    `(tactic| (by_cases hk : $k = $x
               · simp [Function.update_apply, hk, *]
               · simp [Function.update_apply, hk, *]))
  | `(tactic| chain_at $k [$x:term, $xs:term,*]) =>
    `(tactic| (by_cases hk : $k = $x
               · simp [Function.update_apply, hk, *]
               · chain_at $k [$xs,*]))

/-- Structured programs on the Boolean stacks `K`. A test or a loop test is
one transition ending in a Boolean jump. A call runs a routine from a fixed
entry and continues with the flow chosen by its exit. -/
inductive Flow (K : Type) : Type 1
  | nop
  | step (c : Code K Unit)
  | seq (p q : Flow K)
  | test (c : Code K Bool) (p q : Flow K)
  | loop (c : Code K Bool) (p : Flow K)
  | call {S E : Type} [Fintype S] [Fintype E] (r : Routine K S E) (s : S) (k : E → Flow K)

namespace Flow

variable {K : Type}

/-- The labels of a compiled flow. -/
def Lbl : Flow K → Type
  | nop => Empty
  | step _ => Unit
  | seq p q => p.Lbl ⊕ q.Lbl
  | test _ p q => Unit ⊕ (p.Lbl ⊕ q.Lbl)
  | loop _ p => Unit ⊕ p.Lbl
  | @call _ S E _ _ _ _ k => S ⊕ (Σ e : E, (k e).Lbl)

instance instFintypeLbl : (p : Flow K) → Fintype p.Lbl
  | nop => inferInstanceAs (Fintype Empty)
  | step _ => inferInstanceAs (Fintype Unit)
  | seq p q =>
    letI := instFintypeLbl p
    letI := instFintypeLbl q
    inferInstanceAs (Fintype (p.Lbl ⊕ q.Lbl))
  | test _ p q =>
    letI := instFintypeLbl p
    letI := instFintypeLbl q
    inferInstanceAs (Fintype (Unit ⊕ (p.Lbl ⊕ q.Lbl)))
  | loop _ p =>
    letI := instFintypeLbl p
    inferInstanceAs (Fintype (Unit ⊕ p.Lbl))
  | @call _ S E _ _ _ _ k =>
    letI := fun e => instFintypeLbl (k e)
    inferInstanceAs (Fintype (S ⊕ (Σ e : E, (k e).Lbl)))

variable {L : Type}

/-- The first label reached, given the placement `ι` and the continuation `n`. -/
def entry : (p : Flow K) → (p.Lbl → L) → L → L
  | nop, _, n => n
  | step _, ι, _ => ι ()
  | seq p q, ι, n => p.entry (fun x => ι (.inl x)) (q.entry (fun x => ι (.inr x)) n)
  | test _ _ _, ι, _ => ι (.inl ())
  | loop _ _, ι, _ => ι (.inl ())
  | call _ s _, ι, _ => ι (.inl s)

/-- The code tree at each label, given the placement and the continuation. -/
def code : (p : Flow K) → (p.Lbl → L) → L → p.Lbl → Code K L
  | nop, _, _, x => x.elim
  | step c, _, n, _ => c.mount (fun k => k) (fun _ => n)
  | seq p q, ι, n, .inl x => p.code (fun y => ι (.inl y)) (q.entry (fun y => ι (.inr y)) n) x
  | seq _ q, ι, n, .inr x => q.code (fun y => ι (.inr y)) n x
  | test c p q, ι, n, .inl _ => c.mount (fun k => k) fun b =>
      if b then p.entry (fun y => ι (.inr (.inl y))) n else q.entry (fun y => ι (.inr (.inr y))) n
  | test _ p _, ι, n, .inr (.inl x) => p.code (fun y => ι (.inr (.inl y))) n x
  | test _ _ q, ι, n, .inr (.inr x) => q.code (fun y => ι (.inr (.inr y))) n x
  | loop c p, ι, n, .inl _ => c.mount (fun k => k) fun b =>
      if b then p.entry (fun y => ι (.inr y)) (ι (.inl ())) else n
  | loop _ p, ι, _, .inr x => p.code (fun y => ι (.inr y)) (ι (.inl ())) x
  | call r _ k, ι, n, .inl s => (r s).mount (fun k => k)
      (Sum.elim (fun t => ι (.inl t)) (fun e => (k e).entry (fun y => ι (.inr ⟨e,y⟩)) n))
  | call _ _ k, ι, n, .inr ⟨e,x⟩ => (k e).code (fun y => ι (.inr ⟨e,y⟩)) n x

end Flow

variable {K L : Type} [DecidableEq K]

theorem execute_relabel {L' : Type} (g : L → L') (c : Code K L) (s : Store K) :
    execute (c.mount (fun k => k) g) s = ((execute c s).1.map g,(execute c s).2) := by
  induction c generalizing s with
  | jump l => rfl
  | halt => rfl
  | put k b q ih => exact ih _
  | take k f ih => exact ih _ _

/-- Big-step runs with the exact number of transitions. -/
inductive Runs : Flow K → Store K → Store K → ℕ → Prop
  | nop {s} : Runs .nop s s 0
  | step {c s t} (h : execute c s = (some (),t)) : Runs (.step c) s t 1
  | seq {p q s t u a b} (hp : Runs p s t a) (hq : Runs q t u b) : Runs (.seq p q) s u (a+b)
  | yes {c p q s t u a} (h : execute c s = (some true,t)) (hp : Runs p t u a) :
      Runs (.test c p q) s u (a+1)
  | no {c p q s t u a} (h : execute c s = (some false,t)) (hq : Runs q t u a) :
      Runs (.test c p q) s u (a+1)
  | again {c p s t u v a b} (h : execute c s = (some true,t)) (hp : Runs p t u a)
      (rest : Runs (.loop c p) u v b) : Runs (.loop c p) s v (a+b+1)
  | exit {c p s t} (h : execute c s = (some false,t)) : Runs (.loop c p) s t 1
  | call {S E : Type} [Fintype S] [Fintype E] {r : Routine K S E} {s₀ : S} {k : E → Flow K}
      {e s t u a b} (h : Trace r.prog (some (.inl s₀)) s (some (.inr e)) t a)
      (hk : Runs (k e) t u b) : Runs (.call r s₀ k) s u (a+b)

/-- The program `P` holds the compiled code of `p` at the labels `ι`. -/
def Placed (P : Program K L) (p : Flow K) (ι : p.Lbl → L) (n : L) : Prop :=
  ∀ x, P (ι x) = p.code ι n x

theorem execute_relabel_eq {L' : Type} {g : L → L'} {c : Code K L} {s t : Store K} {l : L}
    (h : execute c s = (some l,t)) : execute (c.mount (fun k => k) g) s = (some (g l),t) := by
  rw [execute_relabel,h]
  rfl

/-- Soundness of compilation: a run is a trace of the same length. -/
theorem Runs.trace {p : Flow K} {s t : Store K} {m : ℕ} (h : Runs p s t m) :
    ∀ {P : Program K L} {ι : p.Lbl → L} {n : L}, Placed P p ι n →
      Trace P (some (p.entry ι n)) s (some n) t m := by
  induction h with
  | nop => exact fun _ => .refl
  | @step c s t e =>
    intro P ι n hp
    exact .step ((congrArg (fun x => execute x s) (hp ())).trans (execute_relabel_eq e)) .refl
  | @seq p q s t u a b _ _ ihp ihq =>
    intro P ι n hp
    have a' := ihp (P := P) (ι := fun x => ι (.inl x)) (n := q.entry (fun x => ι (.inr x)) n)
      (fun x => hp (.inl x))
    have b' := ihq (P := P) (ι := fun x => ι (.inr x)) (n := n) (fun x => hp (.inr x))
    rw [Nat.add_comm]
    exact a'.append b'
  | @yes c p q s t u a e _ ih =>
    intro P ι n hp
    exact .step ((congrArg (fun x => execute x s) (hp (.inl ()))).trans (execute_relabel_eq e))
      (ih (P := P) (ι := fun y => ι (.inr (.inl y))) (fun y => hp (.inr (.inl y))))
  | @no c p q s t u a e _ ih =>
    intro P ι n hp
    exact .step ((congrArg (fun x => execute x s) (hp (.inl ()))).trans (execute_relabel_eq e))
      (ih (P := P) (ι := fun y => ι (.inr (.inr y))) (fun y => hp (.inr (.inr y))))
  | @again c p s t u v a b e _ _ ihp ihr =>
    intro P ι n hp
    have body := ihp (P := P) (ι := fun y => ι (.inr y)) (n := ι (.inl ()))
      (fun y => hp (.inr y))
    have rest := ihr hp
    have first : Trace P (some ((Flow.loop c p).entry ι n)) s
        (some (p.entry (fun y => ι (.inr y)) (ι (.inl ())))) t 1 :=
      .step ((congrArg (fun x => execute x s) (hp (.inl ()))).trans (execute_relabel_eq e)) .refl
    have g := (first.append body).append rest
    rwa [show b+(a+1) = a+b+1 by omega] at g
  | @exit c p s t e =>
    intro P ι n hp
    exact .step ((congrArg (fun x => execute x s) (hp (.inl ()))).trans (execute_relabel_eq e)) .refl
  | @call S E _ _ r s₀ k e s t u a b tr _ ih =>
    intro P ι n hp
    have hm : Mounted P (Rename.id K) r (fun x => ι (.inl x))
        (fun e => (k e).entry (fun y => ι (.inr ⟨e,y⟩)) n) := fun x => hp (.inl x)
    have first := Trace.mount hm s tr
    rw [Rename.id_embed,Rename.id_embed] at first
    have rest := ih (P := P) (ι := fun y => ι (.inr ⟨e,y⟩)) (n := n) (fun y => hp (.inr ⟨e,y⟩))
    rw [Nat.add_comm]
    exact first.append rest

/-- Restate the final store and the cost of a run. -/
theorem Runs.congr {p : Flow K} {s t t' : Store K} {m m' : ℕ} (h : Runs p s t m)
    (ht : t = t') (hm : m = m') : Runs p s t' m' := ht ▸ hm ▸ h

/-! ### Loops with an invariant -/

/-- A loop whose test succeeds on the stores `P i` for `i < n` and fails on `P n`. -/
theorem Runs.loop_of {c : Code K Bool} {p : Flow K} (n : ℕ) (P Q : ℕ → Store K)
    (cost : ℕ → ℕ) {T : Store K}
    (go : ∀ i < n, execute c (P i) = (some true,Q i))
    (body : ∀ i < n, Runs p (Q i) (P (i+1)) (cost i))
    (stop : execute c (P n) = (some false,T)) :
    Runs (.loop c p) (P 0) T ((Finset.range n).sum (fun i => cost i + 1) + 1) := by
  suffices h : ∀ m ≤ n, Runs (.loop c p) (P (n-m)) T
      ((Finset.range m).sum (fun i => cost (n-m+i) + 1) + 1) by
    simpa using h n le_rfl
  intro m
  induction m with
  | zero =>
    intro _
    simpa using Runs.exit stop
  | succ m ih =>
    intro hm
    have r := ih (by omega)
    rw [show n-m = n-(m+1)+1 by omega] at r
    have g := Runs.again (go _ (by omega)) (body _ (by omega)) r
    have e : (Finset.range (m+1)).sum (fun i => cost (n-(m+1)+i) + 1) =
        cost (n-(m+1)) + 1 + (Finset.range m).sum (fun i => cost (n-(m+1)+1+i) + 1) := by
      rw [Finset.sum_range_succ',add_comm]
      simp only [Nat.add_zero]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Nat.add_assoc,Nat.add_comm 1 i]
    rw [e]
    convert g using 1
    ring

/-! ### Bounded runs -/

/-- A run of at most `b` transitions. -/
def RunsLE (p : Flow K) (s t : Store K) (b : ℕ) : Prop := ∃ m ≤ b, Runs p s t m

theorem Runs.le {p : Flow K} {s t : Store K} {m b : ℕ} (h : Runs p s t m) (hb : m ≤ b) :
    RunsLE p s t b := ⟨m,hb,h⟩

theorem RunsLE.mono {p : Flow K} {s t : Store K} {a b : ℕ} (h : RunsLE p s t a) (hb : a ≤ b) :
    RunsLE p s t b := by
  obtain ⟨m,hm,r⟩ := h
  exact ⟨m,hm.trans hb,r⟩

theorem RunsLE.congr {p : Flow K} {s s' t t' : Store K} {a b : ℕ} (h : RunsLE p s t a)
    (hs : s = s') (ht : t = t') (hb : a ≤ b) : RunsLE p s' t' b := hs ▸ ht ▸ h.mono hb

theorem RunsLE.seq {p q : Flow K} {s t u : Store K} {a b : ℕ}
    (hp : RunsLE p s t a) (hq : RunsLE q t u b) : RunsLE (.seq p q) s u (a+b) := by
  obtain ⟨m,hm,r⟩ := hp
  obtain ⟨m',hm',r'⟩ := hq
  exact ⟨m+m',Nat.add_le_add hm hm',.seq r r'⟩

theorem RunsLE.yes {c : Code K Bool} {p q : Flow K} {s t u : Store K} {a : ℕ}
    (h : execute c s = (some true,t)) (hp : RunsLE p t u a) : RunsLE (.test c p q) s u (a+1) := by
  obtain ⟨m,hm,r⟩ := hp
  exact ⟨m+1,by omega,.yes h r⟩

theorem RunsLE.no {c : Code K Bool} {p q : Flow K} {s t u : Store K} {a : ℕ}
    (h : execute c s = (some false,t)) (hq : RunsLE q t u a) : RunsLE (.test c p q) s u (a+1) := by
  obtain ⟨m,hm,r⟩ := hq
  exact ⟨m+1,by omega,.no h r⟩

theorem RunsLE.call {S E : Type} [Fintype S] [Fintype E] {r : Routine K S E} {s₀ : S}
    {k : E → Flow K} {e : E} {s t u : Store K} {a b : ℕ}
    (h : Trace r.prog (some (.inl s₀)) s (some (.inr e)) t a) (hk : RunsLE (k e) t u b) :
    RunsLE (.call r s₀ k) s u (a+b) := by
  obtain ⟨m,hm,r'⟩ := hk
  exact ⟨a+m,by omega,.call h r'⟩

/-- A loop with a bounded body: `n` passes cost at most `n*(c+1)+1`. -/
theorem RunsLE.again {c : Code K Bool} {p : Flow K} {s t u v : Store K} {a b : ℕ}
    (h : execute c s = (some true,t)) (hp : RunsLE p t u a) (rest : RunsLE (.loop c p) u v b) :
    RunsLE (.loop c p) s v (a+b+1) := by
  obtain ⟨m,hm,r⟩ := hp
  obtain ⟨m',hm',r'⟩ := rest
  exact ⟨m+m'+1,by omega,.again h r r'⟩

theorem RunsLE.exit {c : Code K Bool} {p : Flow K} {s t : Store K}
    (h : execute c s = (some false,t)) : RunsLE (.loop c p) s t 1 := ⟨1,le_rfl,.exit h⟩

theorem RunsLE.loop_of {c : Code K Bool} {p : Flow K} (n : ℕ) (P Q : ℕ → Store K) (b : ℕ)
    {T : Store K}
    (go : ∀ i < n, execute c (P i) = (some true,Q i))
    (body : ∀ i < n, RunsLE p (Q i) (P (i+1)) b)
    (stop : execute c (P n) = (some false,T)) :
    RunsLE (.loop c p) (P 0) T (n*(b+1)+1) := by
  classical
  choose cost hc hr using body
  let f : ℕ → ℕ := fun i => if h : i < n then cost i h else 0
  have r := Runs.loop_of n P Q f go (fun i hi => by simpa [f,hi] using hr i hi) stop
  refine ⟨_,?_,r⟩
  have : (Finset.range n).sum (fun i => f i + 1) ≤ (Finset.range n).sum (fun _ => b + 1) :=
    Finset.sum_le_sum fun i hi => by
      have hi' := Finset.mem_range.mp hi
      simp only [f,hi',dite_true]
      exact Nat.add_le_add_right (hc i hi') 1
  simp only [Finset.sum_const,Finset.card_range,smul_eq_mul] at this
  omega

/-! ### Programs and routines on other stacks -/

/-- A program whose code at `g l` is the code of `P` at `l`, with jump targets
mapped by `g`, follows every trace of `P`. -/
theorem Trace.relabel {L' : Type} {P : Program K L} {Q : Program K L'} {g : L → L'}
    (hg : ∀ l, Q (g l) = (P l).mount (fun k => k) g) {i j : Option L} {s t : Store K} {n : ℕ}
    (h : Trace P i s j t n) : Trace Q (i.map g) s (j.map g) t n := by
  induction h with
  | refl => exact .refl
  | @step i s j t l u n e _ ih =>
    refine .step ?_ ih
    rw [hg,execute_relabel,e]

/-- A program as a routine: the labels with `g l = .inr e` become the exits. -/
def routineOf {E : Type} (P : Program K L) (g : L → L ⊕ E) : Routine K L E :=
  fun l => (P l).mount (fun k => k) g

/-- A trace of `P` between labels that `g` keeps and an exit is a trace of the
routine, provided every exit label of `P` halts. -/
theorem routineOf_trace {E : Type} {P : Program K L} {g : L → L ⊕ E}
    (hg : ∀ l, g l = .inl l ∨ ∃ e, g l = .inr e ∧ P l = .halt)
    {a b : L} {e : E} {s t : Store K} {n : ℕ} (ha : g a = .inl a) (hb : g b = .inr e)
    (h : Trace P (some a) s (some b) t n) :
    Trace (routineOf P g).prog (some (.inl a)) s (some (.inr e)) t n := by
  have r := Trace.relabel (Q := (routineOf P g).prog) (g := g) (fun l => ?_) h
  · simpa [ha,hb] using r
  · rcases hg l with e | ⟨e',e,f⟩
    · rw [e]
      rfl
    · rw [e,f]
      rfl

/-- A routine run on the stacks `κ k` in place of `k`. -/
def Routine.onto {K' S E : Type} (κ : K → K') (r : Routine K S E) : Routine K' S E :=
  fun x => (r x).mount κ id

/-- A routine trace is a trace of the routine on renamed stacks, with the
stacks outside the image untouched and the same number of transitions. -/
theorem Routine.onto_trace {K' S E : Type} [DecidableEq K'] (ρ : Rename K K')
    (r : Routine K S E) (rest : Store K') {a : S} {e : E} {s t : Store K} {n : ℕ}
    (h : Trace r.prog (some (.inl a)) s (some (.inr e)) t n) :
    Trace (r.onto ρ.map).prog (some (.inl a)) (ρ.embed rest s) (some (.inr e))
      (ρ.embed rest t) n :=
  Trace.mount (ι := Sum.inl) (ε := Sum.inr) (fun x => by rw [Sum.elim_inl_inr]; rfl) rest h

/-! ### The frame rule -/

/-- The code tree never names the stack `A`. -/
def Code.avoids (A : K) : Code K L → Bool
  | .jump _ => true
  | .halt => true
  | .put k _ q => k != A && q.avoids A
  | .take k f => k != A && (f none).avoids A && (f (some false)).avoids A &&
      (f (some true)).avoids A

/-- No code of the flow names the stack `A`. -/
def Flow.Avoids (A : K) : Flow K → Prop
  | .nop => True
  | .step c => c.avoids A = true
  | .seq p q => p.Avoids A ∧ q.Avoids A
  | .test c p q => c.avoids A = true ∧ p.Avoids A ∧ q.Avoids A
  | .loop c p => c.avoids A = true ∧ p.Avoids A
  | @Flow.call _ S _ _ _ r _ k => (∀ s : S, (r s).avoids A = true) ∧ ∀ e, (k e).Avoids A

local notation:max s "[" k " ↦ " v "]" => Function.update s k v

theorem execute_avoids {A : K} {c : Code K L} (hc : c.avoids A = true) (s : Store K)
    (x : List Bool) :
    execute c (s[A ↦ x]) = ((execute c s).1,(execute c s).2[A ↦ x]) ∧
      (execute c s).2 A = s A := by
  induction c generalizing s with
  | jump l => exact ⟨rfl,rfl⟩
  | halt => exact ⟨rfl,rfl⟩
  | put k b q ih =>
    simp only [Code.avoids,Bool.and_eq_true,bne_iff_ne,ne_eq] at hc
    have e : (s[A ↦ x]) k = s k := Function.update_of_ne hc.1 _ _
    obtain ⟨h1,h2⟩ := ih hc.2 (s[k ↦ b :: s k])
    refine ⟨?_,?_⟩
    · simp only [execute,e]
      rw [Function.update_comm (Ne.symm hc.1)]
      exact h1
    · simp only [execute]
      rw [h2,Function.update_of_ne (Ne.symm hc.1)]
  | take k f ih =>
    simp only [Code.avoids,Bool.and_eq_true,bne_iff_ne,ne_eq] at hc
    obtain ⟨⟨⟨hk,hn⟩,hf⟩,ht⟩ := hc
    have e : (s[A ↦ x]) k = s k := Function.update_of_ne hk _ _
    have ho : ∀ o, (f o).avoids A = true := by
      intro o
      rcases o with _|_|_
      · exact hn
      · exact hf
      · exact ht
    obtain ⟨h1,h2⟩ := ih (s k).head? (ho _) (s[k ↦ (s k).tail])
    refine ⟨?_,?_⟩
    · simp only [execute,e]
      rw [Function.update_comm (Ne.symm hk)]
      exact h1
    · simp only [execute]
      rw [h2,Function.update_of_ne (Ne.symm hk)]

theorem Trace.frame {P : Program K L} {A : K} (hP : ∀ l, (P l).avoids A = true)
    {i j : Option L} {s t : Store K} {n : ℕ} (h : Trace P i s j t n) (x : List Bool) :
    Trace P i (s[A ↦ x]) j (t[A ↦ x]) n ∧ t A = s A := by
  induction h with
  | refl => exact ⟨.refl,rfl⟩
  | @step a s₀ b s₁ l u m e _ ih =>
    obtain ⟨h1,h2⟩ := execute_avoids (hP a) s₀ x
    rw [e] at h1 h2
    exact ⟨.step h1 ih.1,ih.2.trans h2⟩

/-- The frame rule: a flow that never names `A` leaves it untouched and runs the
same way whatever `A` holds. -/
theorem Runs.frame {p : Flow K} {A : K} (hp : p.Avoids A) {s t : Store K} {n : ℕ}
    (h : Runs p s t n) (x : List Bool) : Runs p (s[A ↦ x]) (t[A ↦ x]) n ∧ t A = s A := by
  induction h with
  | nop => exact ⟨.nop,rfl⟩
  | @step c s t e =>
    obtain ⟨h1,h2⟩ := execute_avoids (show c.avoids A = true from hp) s x
    rw [e] at h1 h2
    exact ⟨.step h1,h2⟩
  | seq _ _ ihp ihq =>
    obtain ⟨a,b⟩ := ihp hp.1
    obtain ⟨c,d⟩ := ihq hp.2
    exact ⟨.seq a c,d.trans b⟩
  | @yes c p q s t u a e _ ih =>
    obtain ⟨h1,h2⟩ := execute_avoids hp.1 s x
    rw [e] at h1 h2
    obtain ⟨a',b'⟩ := ih hp.2.1
    exact ⟨.yes h1 a',b'.trans h2⟩
  | @no c p q s t u a e _ ih =>
    obtain ⟨h1,h2⟩ := execute_avoids hp.1 s x
    rw [e] at h1 h2
    obtain ⟨a',b'⟩ := ih hp.2.2
    exact ⟨.no h1 a',b'.trans h2⟩
  | @again c p s t u v a b e _ _ ihp ihr =>
    obtain ⟨h1,h2⟩ := execute_avoids hp.1 s x
    rw [e] at h1 h2
    obtain ⟨a',b'⟩ := ihp hp.2
    obtain ⟨c',d'⟩ := ihr hp
    exact ⟨.again h1 a' c',d'.trans (b'.trans h2)⟩
  | @exit c p s t e =>
    obtain ⟨h1,h2⟩ := execute_avoids hp.1 s x
    rw [e] at h1 h2
    exact ⟨.exit h1,h2⟩
  | @call S E _ _ r s₀ k e s t u a b tr _ ih =>
    have hr : ∀ l, (r.prog l).avoids A = true := by
      intro l
      rcases l with l|l
      · exact hp.1 l
      · rfl
    obtain ⟨h1,h2⟩ := tr.frame hr x
    obtain ⟨a',b'⟩ := ih (hp.2 e)
    exact ⟨.call h1 a',b'.trans h2⟩

theorem RunsLE.frame {p : Flow K} {A : K} (hp : p.Avoids A) {s t : Store K} {n : ℕ}
    (h : RunsLE p s t n) (x : List Bool) : RunsLE p (s[A ↦ x]) (t[A ↦ x]) n ∧ t A = s A := by
  obtain ⟨m,hm,r⟩ := h
  obtain ⟨a,b⟩ := r.frame hp x
  exact ⟨⟨m,hm,a⟩,b⟩

/-! ### Flows on the ports -/

/-- The body of the framed program compiled from a flow on the ports. -/
def Flow.body (F : Flow (Port K)) : Body K F.Lbl := F.code Label.body Label.trim

omit [DecidableEq K] in
theorem Flow.placed (F : Flow (Port K)) (e : F.Lbl) :
    Placed (framed e F.body) F Label.body Label.trim := fun _ => rfl

/-- A run of a flow on the ports is a trace of the framed program, from the
flow's first label to the trimming scan. -/
theorem Flow.framed_trace (F : Flow (Port K)) (e : F.Lbl)
    (he : F.entry Label.body Label.trim = Label.body e)
    {s t : Store (Port K)} {n : ℕ} (h : Runs F s t n) :
    Trace (framed e F.body) (some (.body e)) s (some .trim) t n := by
  have g := h.trace (F.placed e)
  rwa [he] at g

end HasseCounting.Stack
