import MathProofs.HasseJump.CountTargetInput

/-! # Identification of every recorded target with the compiler's layout -/

namespace HasseJump.CountProgram.Targets
open HasseTreedepth Param
open Binary (Graph Matrix Word Rows value)
open Frontier Transfer Traversal Sheets
open Builder (layout)
open scoped Classical

abbrev Description := Bool × Word × List ℕ × List Row

def unpackRows (t : Rows) : List Row := t.map fun e => (e.1,(value e.2 : ℤ))

def unpack (s : Sheet) : Description := (s.1,s.2.1,s.2.2.1,unpackRows s.2.2.2)

variable {n : ℕ}

/-- The exact row order used by the template, with the routed indicator
vector at each tip and an empty vector at each fork. -/
noncomputable def layouts (v : Weight (Fin n)) :
    Frontier.Schedule (Fin n) → Arcs (Fin n) → List Description
  | .tip b, E => [(true,(Binary.pairs n).map (fun e => E e.1 e.2),b.map Fin.val,
      layout v (.tip b) E)]
  | .fork b ls l r, E =>
    layouts v l (fun x y => E x y && Frontier.Schedule.route ls x y) ++
    layouts v r (fun x y => E x y && !Frontier.Schedule.route ls x y) ++
    [(false,[],b.map Fin.val,layout v (.fork b ls l r) E)]

private def number (n : ℕ) : Fin n ↪ ℕ := ⟨Fin.val,Fin.val_injective⟩

private theorem numbered (n : ℕ) :
    (List.finRange n).map (number n) = List.range n := by
  apply List.ext_getElem <;> simp [number]

theorem arcBits_eq (g : Graph) (E : Arcs (Fin n))
    (h : ∀ x y, entry g x.val y.val = E x y) :
    arcBits n g = (Binary.pairs n).map (fun e => E e.1 e.2) := by
  have eq : Binary.decisions n =
      (Binary.pairs n).map (Transport.edge (number n)) := by
    rw [Binary.decisions,← numbered n]
    exact Transport.pairs (number n) _
  rw [arcBits,eq,List.map_map]
  exact List.map_congr_left fun e _ => h e.1 e.2

theorem permissions_eq (P : Poset) :
    permissions P.code.N (coverRows P.code) =
      Guarded.rootMask (Binary.pairs P.code.N) (coversB P.code.rel) := by
  have bit (x : Bool) : (true,x) =
      (decide (x = false → false = false),decide (x = false → false = true)) := by
    cases x <;> decide
  rw [permissions,arcBits_eq _ _ (entry_coverRows P.code),List.map_map,
    Guarded.rootMask,Guarded.mask]
  exact List.map_congr_left fun e _ => bit (coversB P.code.rel e.1 e.2)

variable (w : Weights) (s : Frontier.Schedule (Fin n)) (g : Graph) (E : Arcs (Fin n))

private theorem decoded (h : ∀ x y, entry g x.val y.val = E x y) :
    Binary.decode (routed (clipped n w) (Transport.rename (number n) s) g) =
      s.eval (SignedDecisions.clip (signed n w)) E := by
  rw [routed_eq,decode_table]
  exact Transport.eval_map (number n) s (value ∘ Binary.weight (clipped n w))
    (SignedDecisions.clip (signed n w)) (fun e => clipped_eq w e.1 e.2) (entry g) E h

private theorem rows_eq (h : ∀ x y, entry g x.val y.val = E x y) :
    unpackRows (uniqueRows (routed (clipped n w) (Transport.rename (number n) s) g)) =
      layout (signed n w) s E := by
  rw [layout,unpackRows,unique_spec,decoded w s g E h]

theorem postorder_layouts (h : ∀ x y, entry g x.val y.val = E x y) :
    ((postorder (clipped n w) (Transport.rename (number n) s) g).map (sheet n)).map unpack =
      layouts (signed n w) s E := by
  have bag (b : List (Fin n)) : b.map Fin.val = b.map (number n) := rfl
  induction s generalizing g E with
  | tip b =>
    have row := rows_eq w (.tip b) g E h
    rw [Transport.rename] at row
    simp only [Transport.rename,postorder,List.map_cons,List.map_nil,sheet,answer,unpack,
      Bool.cond_true,layouts,Frontier.Schedule.root,arcBits_eq _ _ h,row,bag]
  | fork b ls l r il ir =>
    have test (x y : Fin n) : Frontier.Schedule.route (ls.map (number n)) x.val y.val =
        Frontier.Schedule.route ls x y := by
      change Frontier.Schedule.route _ (number n x) (number n y) = _
      simp [Frontier.Schedule.route]
    have left := il (routeMatrix g (ls.map (number n)) true)
      (fun x y => E x y && Frontier.Schedule.route ls x y)
      (by
        intro x y
        simpa only [h,test] using entry_route g (ls.map (number n)) true x.val y.val)
    have right := ir (routeMatrix g (ls.map (number n)) false)
      (fun x y => E x y && !Frontier.Schedule.route ls x y)
      (by
        intro x y
        simpa only [h,test] using entry_route g (ls.map (number n)) false x.val y.val)
    have row := rows_eq w (.fork b ls l r) g E h
    rw [Transport.rename] at row
    simp only [Transport.rename,postorder,List.map_append,List.map_cons,List.map_nil,sheet,
      answer,unpack,Bool.cond_false,layouts,Frontier.Schedule.root,left,right,row,bag]

private theorem last_table (m : Matrix) (a : Frontier.Schedule ℕ) (G : Graph) :
    rootRows ((postorder m a G).map (sheet n)) = uniqueRows (routed m a G) := by
  cases a <;> simp [postorder,rootRows,sheet,answer]

variable (P : Poset)

private theorem events_eq :
    (generate P w).2.2 =
      (postorder (clipped P.code.N w) (Transport.rename (number P.code.N) (selected P))
        (coverRows P.code)).map (sheet P.code.N) := by
  let p := P.code
  obtain ⟨m,hm,fit⟩ := automatic_fits P
  have eq : Transport.plan (List.range p.N) (coverRows p) (guess p) =
      Transport.rename (number p.N) (selected P) := by
    rw [← numbered p.N]
    exact Transport.plan_eq (number p.N) (List.finRange p.N) (by simp)
      (List.nodup_finRange _) _ p.rel (entry_coverRows p) _
  change (journal p.N (coverRows p) (guess p) (clipped p.N w)).map (sheet p.N) = _
  rw [journal_eq _ (shape_cover p) fit hm,eq]

theorem generate_layouts :
    (generate P w).2.2.map unpack =
      layouts (signed P.code.N w) (selected P) (coversB P.code.rel) := by
  rw [events_eq]
  exact postorder_layouts w _ _ _ (entry_coverRows P.code)

theorem generate_length : (generate P w).2.2.length ≤ 2*P.code.N+1 := by
  obtain ⟨m,hm,fit⟩ := automatic_fits P
  change ((journal P.code.N (coverRows P.code) (guess P.code) (clipped P.code.N w)).map
    (sheet P.code.N)).length ≤ _
  rw [List.length_map,journal_eq _ (shape_cover P.code) fit hm,postorder_length _ _ _ fit]
  omega

theorem root_spec :
    let t := rootRows (generate P w).2.2
    let v := signed P.code.N w
    unpackRows t = layout v (selected P) (coversB P.code.rel) ∧
      value (Binary.best (t.map Prod.snd)) = baseline P v := by
  dsimp only
  rw [events_eq,last_table]
  refine ⟨rows_eq w _ _ _ (entry_coverRows P.code),?_⟩
  rw [baseline,value_best_unique,decoded w _ _ _ (entry_coverRows P.code)]

end HasseJump.CountProgram.Targets
