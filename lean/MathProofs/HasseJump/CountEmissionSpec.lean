import MathProofs.HasseJump.CountEmission

/-! # The coded log produces the complete recursive template

The induction accepts any earlier log in sync with the given program.
A subtree changes its stack by exactly one frame. This accounts for
both child names even if the two bags and all their keys coincide.
-/

namespace HasseJump.CountProgram.Targets
open Sheets Builder Guarded HasseTreedepth Param
open Binary (pairs Word Rows)
open Frontier.Schedule (route)
open scoped Classical

private theorem divide {xs ys : List Description} {l : List Sheet}
    (h : l.map unpack = xs ++ ys) :
    ∃ a b, l = a ++ b ∧ a.map unpack = xs ∧ b.map unpack = ys := by
  induction xs generalizing l with
  | nil => exact ⟨[],l,rfl,rfl,h⟩
  | cons x xs ih =>
    cases l with
    | nil => simp at h
    | cons u us =>
      obtain ⟨eq,tail⟩ := List.cons.inj h
      obtain ⟨a,b,rfl,ha,hb⟩ := ih tail
      exact ⟨u::a,b,rfl,by rw [List.map_cons,eq,ha],hb⟩

private theorem one_sheet {l : List Sheet} {v : Bool} {m : Word} {b : List ℕ} {rs : List Row}
    (h : l.map unpack = [(v,m,b,rs)]) :
    ∃ t, l = [(v,m,b,t)] ∧ unpackRows t = rs := by
  cases l with
  | nil => simp at h
  | cons u us =>
    obtain ⟨d,z,a,t⟩ := u
    cases us with
    | cons y ys => simp at h
    | nil =>
      have eq : (d,z,a,unpackRows t) = (v,m,b,rs) := (List.cons.inj h).1
      obtain ⟨rfl,eq⟩ := Prod.mk.inj eq
      obtain ⟨rfl,eq⟩ := Prod.mk.inj eq
      obtain ⟨rfl,rows⟩ := Prod.mk.inj eq
      exact ⟨t,rfl,rows⟩

private def Pushed (n : ℕ) (w : Weights) (q : Journal) (rest : List Frame)
    (b : List ℕ) (rs : List Row) (z : Guarded.Block Row) : Prop :=
  q.1 = z.1.length ∧ output n w q = z.1 ∧
    ∃ a, q.2.1 = a :: rest ∧ a.2.2.2.1 = b ∧ Aligned (named a) rs z.2

private theorem push_block (n : ℕ) (w : Weights) (q : Journal) (rest : List Frame)
    (p : Program) (sync : q.1 = p.length) (prev : output n w q = p)
    (d : Bool) (m : Word) (b : List ℕ) (t : Rows) (l r : Frame)
    (rs : List Row) (rows : unpackRows t = rs) (nd : rs.Nodup) (g : Row → RowLine)
    (ok : ∀ x, decodeKey x ∈ rs →
      instruction n w ((q.1,d,m,b,t),l,r) x = g (decodeKey x)) :
    let a : Frame := (q.1,d,m,b,t)
    Pushed n w (q.1 + 2*t.length,a :: rest,(a,l,r) :: q.2.2) rest b rs (emit p g rs) := by
  subst rs
  let u : Action := ((q.1,d,m,b,t),l,r)
  obtain ⟨lines,names,len⟩ := writes_eq p t (instruction n w u) g nd
    (fun x hx => ok x (List.mem_map_of_mem (f := decodeKey) hx))
  refine ⟨by rw [len,sync],?_,(q.1,d,m,b,t),rfl,rfl,?_⟩
  · have eq : output n w (q.1 + 2*t.length,u.1 :: rest,u :: q.2.2) =
        output n w q ++ block n w u := by
      simp only [output,List.reverse_cons,List.flatMap_append,List.flatMap_cons,
        List.flatMap_nil,List.append_nil]
    rw [eq,prev]
    change p ++ writes q.1 t (instruction n w u) = _
    rw [sync]
    exact lines
  · change Aligned (labelRows q.1 t) _ _
    rw [sync]
    exact names

private theorem run_segment {n : ℕ} (w : Weights)
    (s : Frontier.Schedule (Fin n)) (E : Arcs (Fin n))
    (ready : Ready (signed n w) s E) (l : List Sheet)
    (h : l.map unpack = layouts (signed n w) s E)
    (q : Journal) (p : Program) (sync : q.1 = p.length) (prev : output n w q = p) :
    Pushed n w (l.foldl record q) q.2.1 (s.root.map (number n))
      (layout (signed n w) s E) (build (pairs n) (signed n w) s E p) := by
  induction s generalizing E l q p with
  | tip b =>
    cases ready with
    | leaf nd sub ok =>
      rw [layouts] at h
      obtain ⟨t,rfl,rows⟩ := one_sheet h
      rw [build,buildRows]
      refine push_block n w q q.2.1 p sync prev true ((pairs n).map fun e => E e.1 e.2)
        (b.map (number n)) t dummy dummy _ rows (targetList_nodup _)
        (tip (pairs n) (signed n w) b E) ?_
      exact fun x mem => leafLine_eq w E b nd sub ok x mem
  | fork b ls a c ia ic =>
    cases ready with
    | join nd ok sa sc =>
      let v := signed n w
      let U := fun x y => E x y && route ls x y
      let W := fun x y => E x y && !route ls x y
      have order : l.map unpack = layouts v a U ++ (layouts v c W ++
          [(false,[],b.map (number n),layout v (.fork b ls a c) E)]) := by
        simpa only [layouts,List.append_assoc] using h
      obtain ⟨left,rest,rfl,hl,tail⟩ := divide order
      obtain ⟨right,last,rfl,hr,ht⟩ := divide tail
      obtain ⟨t,rfl,rows⟩ := one_sheet ht
      let pl := build (pairs n) v a U p
      let pr := build (pairs n) v c W pl.1
      let ql := left.foldl record q
      let qr := right.foldl record ql
      obtain ⟨sl,ol,L,stackL,bagL,namesL⟩ := ia U sa left hl q p sync prev
      obtain ⟨sr,oright,R,stackR,bagR,namesR⟩ := ic W sc right hr ql pl.1 sl ol
      have stack : qr.2.1 = R :: L :: q.2.1 := by
        change qr.2.1 = R :: ql.2.1 at stackR
        exact stackR.trans (congrArg (List.cons R) stackL)
      rw [List.foldl_append,List.foldl_append,List.foldl_cons,List.foldl_nil,build,buildRows]
      have step : record qr (false,[],b.map (number n),t) =
          (qr.1 + 2*t.length,(qr.1,false,[],b.map (number n),t) :: q.2.1,
            ((qr.1,false,[],b.map (number n),t),L,R) :: qr.2.2) := by
        simp only [record,stack,Bool.cond_false,List.tail_cons,List.getD_cons_succ,
          List.getD_cons_zero]
      rw [step]
      refine push_block n w qr q.2.1 pr.1 sr oright false [] (b.map (number n)) t L R _ rows
        (targetList_nodup _) (fun u => Guarded.mark []
          (forkLine (fun _ _ => True) v b a.root c.root (layout v a U) (layout v c W)
            pl.2 pr.2 u)) ?_
      intro x mem
      obtain ⟨_,f,_,state,_⟩ := exact_target (s := .fork b ls a c) ok mem
      have code : x.1.g = codeL b f := congrArg State.g state
      simp only [instruction,Bool.cond_false,bagL,bagR]
      exact joinLine_eq (number n) b a.root v c.root (named L) (named R)
        (layout v a U) (layout v c W) pl.2 pr.2 namesL namesR nd x code

theorem emitAll_eq (P : Poset) (w : Weights) :
    emitAll P.code.N w (generate P w).2.2 =
      (prepare P (signed P.code.N w)).2.2.1 := by
  let v := signed P.code.N w
  have sound := selected_sound P (fun _ _ => True) v _ (window_span v)
  have ready := sound.ready (coversB P.code.rel)
    (fun _ _ e => ⟨Finset.mem_univ _,Finset.mem_univ _,of_decide_eq_true e⟩)
  exact (run_segment w _ _ ready _ (generate_layouts w P) (0,[],[]) [] rfl rfl).2.1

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
