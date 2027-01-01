import MathProofs.HasseJump.CountingClass
import MathProofs.HasseTreedepth.BuildWeftCliqueWide

/-! # Membership of ordinary clique counting via negative binary clauses -/

namespace HasseJump.WeightedCNF
open HasseTreedepth Param

def forbidPair (p : ℕ × ℕ) : List Lit := [⟨p.1,false⟩,⟨p.2,false⟩]

def missing (n : ℕ) (a : List (List Bool)) :=
  (List.range n ×ˢ List.range n).filter fun p =>
    !decide (p.1 = p.2) && !(gadjN a p.1 p.2)

def clauses (g : GraphCode) : Rows := (missing g.m (rowsOf g.adj)).map forbidPair

theorem mem_clauses (g : GraphCode) (r : List Lit) :
    r ∈ clauses g ↔ ∃ i j : Fin g.m, i ≠ j ∧ ¬g.graph.Adj i j ∧
      forbidPair (i.val,j.val) = r := by
  rw [clauses,missing,List.mem_map]
  constructor
  · rintro ⟨⟨i,j⟩,mem,eq⟩
    obtain ⟨inRange,test⟩ := List.mem_filter.mp mem
    obtain ⟨hi,hj⟩ := List.mem_product.mp inRange
    let x : Fin g.m := ⟨i,List.mem_range.mp hi⟩
    let y : Fin g.m := ⟨j,List.mem_range.mp hj⟩
    obtain ⟨hne,h⟩ := Bool.and_eq_true_iff.mp test
    rw [Bool.not_eq_true'] at hne h
    change gadjN (rowsOf g.adj) x.val y.val = false at h
    rw [gadjN_rowsOf g x y] at h
    exact ⟨x,y,fun e => of_decide_eq_false hne (congrArg Fin.val e),
      of_decide_eq_false h,eq⟩
  · rintro ⟨i,j,hne,h,rfl⟩
    refine ⟨(i.val,j.val),List.mem_filter.mpr ⟨List.mem_product.mpr
      ⟨List.mem_range.mpr i.isLt,List.mem_range.mpr j.isLt⟩,?_⟩,rfl⟩
    simp only [Bool.and_eq_true_iff,Bool.not_eq_true']
    exact ⟨decide_eq_false (fun e => hne (Fin.ext e)),
      (gadjN_rowsOf g i j).trans (decide_eq_false h)⟩

theorem clauses_valid (g : GraphCode) : WellFormed 2 g.m (clauses g) := by
  intro r hr
  obtain ⟨i,j,_,_,rfl⟩ := (mem_clauses g r).mp hr
  refine ⟨le_rfl,?_⟩
  simp [forbidPair]

theorem clauses_iff (g : GraphCode) (s : Finset (Fin g.m)) :
    Satisfies (clauses g) s ↔ g.graph.IsClique s := by
  have pair (i j : Fin g.m) :
      (forbidPair (i.val,j.val)).any (Lit.eval (bit s)) = true ↔ i ∉ s ∨ j ∉ s := by
    simp [forbidPair,Lit.eval,bit_val]
  rw [Satisfies,List.all_eq_true]
  constructor
  · intro h i hi j hj hne
    by_contra hn
    have no := (pair i j).mp (h _ ((mem_clauses g _).mpr ⟨i,j,hne,hn,rfl⟩))
    exact no.elim (fun a => a hi) (fun b => b hj)
  · intro h r hr
    obtain ⟨i,j,hne,hn,rfl⟩ := (mem_clauses g r).mp hr
    exact (pair i j).mpr (or_iff_not_imp_left.mpr fun hi hj => hn (h (not_not.mp hi) hj hne))

def toFormula (x : GraphCode × ℕ) : Input 2 :=
  ⟨(x.2,x.1.m,clauses x.1),clauses_valid x.1⟩

theorem toFormula_count (x : GraphCode × ℕ) :
    cliques.value x = (weighted 2).value (toFormula x) := by
  have eq : (fun s : Finset (Fin x.1.m) => x.1.graph.IsNClique x.2 s) =
      (fun s => s.card = x.2 ∧ Satisfies (clauses x.1) s) := by
    funext s
    exact propext (by rw [SimpleGraph.isNClique_iff, clauses_iff,and_comm])
  change Nat.card (Cliques x.1.graph x.2) = Nat.card (Models x.2 x.1.m (clauses x.1))
  exact congrArg (fun p => Nat.card (Subtype p)) eq

theorem pts_toFormula {M : CostModel} : PTS M toFormula := by
  have neg : PTS M fun i : ℕ => (⟨i,false⟩ : Lit) :=
    (PTS.ident.pair (PTS.const false)).recode fun _ => rfl
  have row : PTS M forbidPair :=
    (PTS.fst.comp neg).cons' ((PTS.snd.comp neg).cons' (PTS.const []))
  have table : PTS M fun t : ℕ × List (List Bool) => missing t.1 t.2 := by
    unfold missing gadjN entryN
    pts
  have graph : PTS M fun x : GraphCode × ℕ => x.1.toData := PTS.fst.comp GraphCode.toData'
  exact (PTS.snd.pair (graph.fst'.pair ((graph.comp table).comp (PTS.map' row)))).recode
    fun _ => rfl

noncomputable def membership (M : CostModel) : Parsimonious M cliques (weighted 2) := by
  have h := pts_toFormula (M := M)
  refine Parsimonious.ofMap (P := cliques) (Q := weighted 2) toFormula toFormula_count
    (FPTComputable.of_pt h.1 polyIn_csize_clique) id (fun _ => le_rfl) ?_
  obtain ⟨c,e,b⟩ := PolyIn.comp (f := id) h.2 polyIn_csize_clique
  exact ⟨fun _ => c,e,b⟩

theorem cliques_mem (M : CostModel) : SharpW1 M cliques := ⟨2,by decide,⟨membership M⟩⟩

end HasseJump.WeightedCNF
