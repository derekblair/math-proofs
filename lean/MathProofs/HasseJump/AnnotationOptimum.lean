import MathProofs.HasseJump.AnnotationProgramCost
import MathProofs.HasseJump.ExtremaOptimum

/-! # Reading the jump number from the annotation program -/

namespace HasseJump.Clique.Verifier.Sparse.Circuit
open Binary (Word value)
open HasseTreedepth Param
open Extrema.Program (top positiveWord positiveWord_iff pts_top)

def report (q : Packet) (n : ℕ) : List Word × ℕ :=
  let ws := columns q [] (List.range (n+1))
  (ws,n-1-top ws)

theorem pts_report {M : CostModel} : PTS M fun x : Packet × ℕ => report x.1 x.2 := by
  have n : PTS M fun x : Packet × ℕ => x.2 := PTS.snd
  have js := PTS.range' (n.add (PTS.const 1))
  have ws := (PTS.fst.pair ((PTS.const []).pair js)).comp pts_columns
  have finish : PTS M fun x : ℕ × List Word => (x.2,x.1-1-top x.2) :=
    PTS.snd.pair ((PTS.fst.sub (PTS.const 1)).sub (PTS.snd.comp pts_top))
  exact (n.pair ws).comp finish

variable {K : Type} [DecidableEq K] [Fintype K] {ks : List K}

theorem top_eq {V : Type} [Fintype V] (all : ∀ i, i ∈ ks) (t : Term V K) :
    top (columns (prepare ks t) [] (List.range (Fintype.card V+1))) = Sparse.best ks t := by
  let q := prepare ks t
  let ws := columns q [] (List.range (Fintype.card V+1))
  have len : ws.length = Fintype.card V+1 := by
    rw [show ws = _ from columns_eq q [] (List.range (Fintype.card V+1)),
      List.length_map,List.length_range]
  have hit (j : ℕ) (hj : j < ws.length) :
      positiveWord (ws.getD j []) = true ↔ 0 < Counter.count ks t [] j := by
    have atIndex : ws.getD j [] = ask q j [] := by
      rw [getD_of_lt [] hj]
      simp only [ws,columns_eq,List.getElem_map,List.getElem_range]
    rw [atIndex,positiveWord_iff]
    unfold q
    rw [ask_eq all,count_spec all]
  have mem (j : ℕ) :
      j ∈ ((List.range ws.length).filter fun i => positiveWord (ws.getD i [])) ↔
      j ∈ ((Finset.range (Fintype.card V+1)).filter fun i => 0 < Counter.count ks t [] i) := by
    rw [List.mem_filter,List.mem_range,Finset.mem_filter,Finset.mem_range,← len]
    exact and_congr_right (hit j)
  have eq : top ws = Counter.best ks t :=
    le_antisymm (maxList_le fun j h => Finset.le_sup (f := id) ((mem j).mp h))
      (Finset.sup_le fun j h => le_maxList_of_mem ((mem j).mpr h))
  simpa only [ws,q,Counter.best,Sparse.best,column_eq,count_spec all] using eq

theorem report_spec {P : Poset} {t : Term (Fin P.code.N) K} {D : Fin P.code.N → Fin P.code.N → Prop}
    (term : t.Presents true D) (reach : ∀ x y, P.code.rel x y ↔ Relation.TransGen D x y)
    (all : ∀ i, i ∈ ks) :
    let out := report (prepare ks t) P.code.N
    out.1.map value = (List.range (P.code.N+1)).map
      (fun j => (Counter.family ks t P.code.rel [] j).card) ∧
    out.2 = jumpNumber P := by
  have : IsStrictOrder _ P.code.rel := P.isPoset
  refine ⟨columns_spec term reach all [] _,?_⟩
  have eq := (top_eq all t).trans (best_eq term reach all)
  rw [Fintype.card_fin] at eq
  change P.code.N-1-top (columns (prepare ks t) [] (List.range (P.code.N+1))) = _
  rw [eq,jumpNumber]

end HasseJump.Clique.Verifier.Sparse.Circuit
