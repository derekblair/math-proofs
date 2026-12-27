import MathProofs.HasseJump.CountEmission

/-! # The coded log produces the complete recursive template

The induction accepts any earlier log in sync with the given program.
A subtree changes its stack by exactly one frame. This accounts for
both child names even if the two bags and all their keys coincide.
-/

namespace HasseJump.CountProgram.Postorder
open Sheets Builder Guarded HasseTreedepth Param
open Binary (pairs Word)
open Targets (Description number)
open Frontier.Schedule (route)
open scoped Classical

variable {K : Type} {n : ℕ}

def unpack (readKey : K → Row) (t : Sheet K) : Description :=
  (t.1,t.2.1,t.2.2.1,t.2.2.2.map readKey)

def descriptions (table : Layout (Fin n)) :
    Frontier.Schedule (Fin n) → Arcs (Fin n) → List Description
  | .tip b, E => [(true,(pairs n).map (fun e => E e.1 e.2),b.map (number n),
      table (.tip b) E)]
  | .fork b ls l r, E =>
    descriptions table l (fun x y => E x y && route ls x y) ++
    descriptions table r (fun x y => E x y && !route ls x y) ++
    [(false,[],b.map (number n),table (.fork b ls l r) E)]

section
variable {readKey : K → Row}

private theorem divide {xs ys : List Description} {l : List (Sheet K)}
    (h : l.map (unpack readKey) = xs ++ ys) :
    ∃ a b, l = a ++ b ∧ a.map (unpack readKey) = xs ∧ b.map (unpack readKey) = ys := by
  induction xs generalizing l with
  | nil => exact ⟨[],l,rfl,rfl,h⟩
  | cons x xs ih =>
    cases l with
    | nil => simp at h
    | cons u us =>
      obtain ⟨eq,tail⟩ := List.cons.inj h
      obtain ⟨a,b,rfl,ha,hb⟩ := ih tail
      exact ⟨u::a,b,rfl,by rw [List.map_cons,eq,ha],hb⟩

private theorem one_sheet {l : List (Sheet K)} {v : Bool} {m : Word} {b : List ℕ} {rs : List Row}
    (h : l.map (unpack readKey) = [(v,m,b,rs)]) :
    ∃ t, l = [(v,m,b,t)] ∧ t.map readKey = rs := by
  cases l with
  | nil => simp at h
  | cons u us =>
    obtain ⟨d,z,a,t⟩ := u
    cases us with
    | cons y ys => simp at h
    | nil =>
      have eq : (d,z,a,t.map readKey) = (v,m,b,rs) := (List.cons.inj h).1
      obtain ⟨rfl,eq⟩ := Prod.mk.inj eq
      obtain ⟨rfl,eq⟩ := Prod.mk.inj eq
      obtain ⟨rfl,rows⟩ := Prod.mk.inj eq
      exact ⟨t,rfl,rows⟩

end

variable (dflt : K) (readKey : K → Row) (leaf : Leaf K) (joinRows : Join K)

private def Pushed (q : Journal K) (rest : List (Frame K))
    (b : List ℕ) (rs : List Row) (z : Guarded.Block Row) : Prop :=
  q.1 = z.1.length ∧ output dflt leaf joinRows q = z.1 ∧
    ∃ a, q.2.1 = a :: rest ∧ a.2.2.2.1 = b ∧ Aligned readKey (named dflt a) rs z.2

private theorem push_block (q : Journal K) (rest : List (Frame K))
    (p : Program) (sync : q.1 = p.length) (prev : output dflt leaf joinRows q = p)
    (d : Bool) (m : Word) (b : List ℕ) (t : List K) (l r : Frame K)
    (rs : List Row) (rows : t.map readKey = rs) (nd : rs.Nodup) (g : Row → RowLine)
    (ok : ∀ x, readKey x ∈ rs →
      instruction dflt leaf joinRows ((q.1,d,m,b,t),l,r) x = g (readKey x)) :
    let a : Frame K := (q.1,d,m,b,t)
    Pushed dflt readKey leaf joinRows (q.1 + 2*t.length,a :: rest,(a,l,r) :: q.2.2)
      rest b rs (emit p g rs) := by
  subst rs
  let u : Action K := ((q.1,d,m,b,t),l,r)
  obtain ⟨lines,names,len⟩ := writes_eq dflt readKey p t (instruction dflt leaf joinRows u) g nd
    (fun x hx => ok x (List.mem_map_of_mem (f := readKey) hx))
  refine ⟨by rw [len,sync],?_,(q.1,d,m,b,t),rfl,rfl,?_⟩
  · have eq : output dflt leaf joinRows (q.1 + 2*t.length,u.1 :: rest,u :: q.2.2) =
        output dflt leaf joinRows q ++ block dflt leaf joinRows u := by
      simp only [output,List.reverse_cons,List.flatMap_append,List.flatMap_cons,
        List.flatMap_nil,List.append_nil]
    rw [eq,prev]
    change p ++ writes dflt q.1 t (instruction dflt leaf joinRows u) = _
    rw [sync]
    exact lines
  · change Aligned readKey (labelRows dflt q.1 t) _ _
    rw [sync]
    exact names

/-- The local proof obligations are independent of stack offsets. A
layout may include rows with no realizing selection. -/
structure Valid (v : Weight (Fin n)) (table : Layout (Fin n)) : Prop where
  unique : ∀ s E, (table s E).Nodup
  tipLine : ∀ (b : List (Fin n)) (E : Arcs (Fin n)), b.Nodup → endsOf E ⊆ b.toFinset →
    Correct (SignedDecisions.clip v) E b
      ((Frontier.Schedule.tip b).eval (SignedDecisions.clip v) E) →
    ∀ x, readKey x ∈ table (.tip b) E →
      leaf ((pairs n).map fun e => E e.1 e.2) (b.map (number n)) x =
        tip (pairs n) v b E (readKey x)
  forkLine : ∀ (b ls : List (Fin n)) (l r : Frontier.Schedule (Fin n)) (E : Arcs (Fin n)),
    b.Nodup → Correct (SignedDecisions.clip v) E b
      ((Frontier.Schedule.fork b ls l r).eval (SignedDecisions.clip v) E) →
    ∀ xs ys rs ts i j, Aligned readKey xs rs i → Aligned readKey ys ts j →
    ∀ x, readKey x ∈ table (.fork b ls l r) E →
      joinRows (b.map (number n)) (l.root.map (number n)) (r.root.map (number n)) xs ys x =
        Guarded.mark [] (Builder.forkLine (fun _ _ => True) v b l.root r.root rs ts i j (readKey x))

variable {v : Weight (Fin n)} {table : Layout (Fin n)}

private theorem run_segment (valid : Valid readKey leaf joinRows v table)
    (s : Frontier.Schedule (Fin n)) (E : Arcs (Fin n))
    (ready : Ready v s E) (l : List (Sheet K))
    (h : l.map (unpack readKey) = descriptions table s E)
    (q : Journal K) (p : Program) (sync : q.1 = p.length) (prev : output dflt leaf joinRows q = p) :
    Pushed dflt readKey leaf joinRows (l.foldl record q) q.2.1 (s.root.map (number n))
      (table s E) (buildRows (pairs n) v table s E p) := by
  induction s generalizing E l q p with
  | tip b =>
    cases ready with
    | leaf nd sub ok =>
      rw [descriptions] at h
      obtain ⟨t,rfl,rows⟩ := one_sheet h
      rw [buildRows]
      refine push_block dflt readKey leaf joinRows q q.2.1 p sync prev true
        ((pairs n).map fun e => E e.1 e.2)
        (b.map (number n)) t (dummy K) (dummy K) _ rows (valid.unique (.tip b) E)
        (tip (pairs n) v b E) ?_
      exact valid.tipLine b E nd sub ok
  | fork b ls a c ia ic =>
    cases ready with
    | join nd ok sa sc =>
      let U := fun x y => E x y && route ls x y
      let W := fun x y => E x y && !route ls x y
      have order : l.map (unpack readKey) = descriptions table a U ++ (descriptions table c W ++
          [(false,[],b.map (number n),table (.fork b ls a c) E)]) := by
        simpa only [descriptions,List.append_assoc] using h
      obtain ⟨left,rest,rfl,hl,tail⟩ := divide order
      obtain ⟨right,last,rfl,hr,ht⟩ := divide tail
      obtain ⟨t,rfl,rows⟩ := one_sheet ht
      let pl := buildRows (pairs n) v table a U p
      let pr := buildRows (pairs n) v table c W pl.1
      let ql := left.foldl record q
      let qr := right.foldl record ql
      obtain ⟨sl,ol,L,stackL,bagL,namesL⟩ := ia U sa left hl q p sync prev
      obtain ⟨sr,oright,R,stackR,bagR,namesR⟩ := ic W sc right hr ql pl.1 sl ol
      have stack : qr.2.1 = R :: L :: q.2.1 := by
        change qr.2.1 = R :: ql.2.1 at stackR
        exact stackR.trans (congrArg (List.cons R) stackL)
      rw [List.foldl_append,List.foldl_append,List.foldl_cons,List.foldl_nil,buildRows]
      have step : record qr (false,[],b.map (number n),t) =
          (qr.1 + 2*t.length,(qr.1,false,[],b.map (number n),t) :: q.2.1,
            ((qr.1,false,[],b.map (number n),t),L,R) :: qr.2.2) := by
        simp only [record,stack,Bool.cond_false,List.tail_cons,List.getD_cons_succ,
          List.getD_cons_zero]
      rw [step]
      refine push_block dflt readKey leaf joinRows qr q.2.1 pr.1 sr oright false []
        (b.map (number n)) t L R _ rows
        (valid.unique (.fork b ls a c) E) (fun u => Guarded.mark []
          (forkLine (fun _ _ => True) v b a.root c.root (table a U) (table c W)
            pl.2 pr.2 u)) ?_
      intro x mem
      simp only [instruction,Bool.cond_false,bagL,bagR]
      exact valid.forkLine b ls a c E nd ok _ _ _ _ _ _ namesL namesR x mem

theorem emitAll_eq (valid : Valid readKey leaf joinRows v table)
    (s : Frontier.Schedule (Fin n)) (E : Arcs (Fin n)) (ready : Ready v s E)
    (l : List (Sheet K)) (h : l.map (unpack readKey) = descriptions table s E) :
    emitAll dflt leaf joinRows l = (buildRows (pairs n) v table s E []).1 :=
  (run_segment dflt readKey leaf joinRows valid s E ready l h (0,[],[]) [] rfl rfl).2.1

end HasseJump.CountProgram.Postorder

namespace HasseJump.CountProgram.Targets
open Sheets Builder Guarded HasseTreedepth Param
open Binary (pairs Word)
open scoped Classical

private theorem layout_eq {n : ℕ} (v : Weight (Fin n))
    (s : Frontier.Schedule (Fin n)) (E : Arcs (Fin n)) :
    layouts v s E = Postorder.descriptions (layout v) s E := by
  induction s generalizing E with
  | tip b => rfl
  | fork b ls l r il ir => simp only [layouts,Postorder.descriptions,il,ir]

private theorem valid {n : ℕ} (w : Weights) :
    Postorder.Valid decodeKey (leafLine n w) joinLine (signed n w) (layout (signed n w)) := by
  refine ⟨fun _ _ => targetList_nodup _,?_,?_⟩
  · intro b E nd sub ok x mem
    exact leafLine_eq w E b nd sub ok x mem
  · intro b ls l r E nd ok xs ys rs ts i j left right x mem
    obtain ⟨_,f,_,state,_⟩ := exact_target (s := .fork b ls l r) ok mem
    have code : x.1.g = codeL b f := congrArg State.g state
    exact joinLine_eq (number n) b l.root (signed n w) r.root xs ys rs ts i j left right nd x code

theorem emitAll_eq (P : Poset) (w : Weights) :
    emitAll P.code.N w (generate P w).2.2 =
      (prepare P (signed P.code.N w)).2.2.1 := by
  let v := signed P.code.N w
  have sound := selected_sound P (fun _ _ => True) v _ (window_span v)
  have ready := sound.ready (coversB P.code.rel)
    (fun _ _ e => ⟨Finset.mem_univ _,Finset.mem_univ _,of_decide_eq_true e⟩)
  have h := generate_layouts w P
  rw [layout_eq] at h
  exact Postorder.emitAll_eq emptyKey decodeKey (leafLine P.code.N w) joinLine
    (valid w) _ _ ready _ h

theorem template_eq (P : Poset) (w : Weights) :
    template P w = prepare P (signed P.code.N w) := by
  rw [template,compile,emitAll_eq]
  exact complete_eq P w

theorem count_template (P : Poset) (w : Weights) (bits : Word)
    (h : bits.length ≤ P.code.N * P.code.N) :
    Binary.value (Guarded.count (template P w) bits) =
      (PrefixRank.fiber SignedDecisions.bit
        (SignedDecisions.winners (signed P.code.N w) P.code.rel)
        ((pairs P.code.N).zip bits).reverse).card := by
  rw [template_eq]
  exact Guarded.count_eq _ _ _ h

end HasseJump.CountProgram.Targets
