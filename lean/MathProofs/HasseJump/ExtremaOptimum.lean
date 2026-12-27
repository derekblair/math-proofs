import MathProofs.HasseJump.ExtremaPacket
import MathProofs.HasseJump.BinaryCost

/-! # Recover the optimum from the shared binary histogram -/
namespace HasseJump.Extrema.Program
open Clique HasseTreedepth Param
open Binary (Word value)

def positiveWord (w : Word) := (Binary.scan [true] w (Binary.width [true] w)).2.2

def top (ws : List Word) :=
  maxList ((List.range ws.length).filter fun j => positiveWord (ws.getD j []))

def report (q : Packet) : List Word × ℕ :=
  let ws := bins q
  (ws,q.1 - 1 - top ws)

theorem positiveWord_iff (w : Word) : positiveWord w = true ↔ 0 < value w := by
  have h := Binary.scan_le [true] w (Binary.width [true] w)
  simp only [Binary.low,Binary.width,List.take_of_length_le (le_max_left [true].length w.length),
    List.take_of_length_le (le_max_right [true].length w.length)] at h
  exact h

variable {M : CostModel}

theorem pts_top : PTS M top := by
  have ws : PTS M fun x : List Word => x := PTS.ident
  have col : PTS M fun x : List Word × ℕ => x.1.getD x.2 [] :=
    PTS.getD' PTS.fst PTS.snd []
  have yes : PTS M fun x : List Word × ℕ => positiveWord (x.1.getD x.2 []) :=
    (((PTS.const [true]).pair col).comp Binary.pts_scan).snd'.snd'
  exact pts_maxList (PTS.filter₂ (PTS.range' (PTS.length' ws)) yes)

theorem pts_report : PTS M report := by
  have finish : PTS M fun x : ℕ × List Word => (x.2,x.1-1-top x.2) :=
    PTS.snd.pair ((PTS.fst.sub (PTS.const 1)).sub (PTS.snd.comp pts_top))
  exact (PTS.fst.pair pts_bins).comp finish

open scoped Classical
noncomputable section
variable {V K : Type} [DecidableEq V] [DecidableEq K] [Fintype V] {t : Term V K}

theorem top_ranked {E : Sheets.Arcs V} (pres : t.Presents true (fun x y => E x y = true))
    (d : V → ℕ) (hd : ∀ x y, E x y = true → d x < d y) :
    top (bins (prepare t)) = best t := by
  let ws := bins (prepare t)
  have len : ws.length = Fintype.card V + 1 := by
    unfold ws
    rw [(bins_shape _).1,prepare_card]
  have hit (j : ℕ) (hj : j < ws.length) :
      positiveWord (ws.getD j []) = true ↔ 0 < histogram t j := by
    have atIndex : ws.getD j [] = bin (prepare t) j := by
      have bound : j < ((List.range ((prepare t).1+1)).map (bin (prepare t))).length := by
        simpa only [ws,bins_eq] using hj
      rw [show ws = _ from bins_eq (prepare t),getD_of_lt [] bound,
        List.getElem_map,List.getElem_range]
    rw [atIndex,positiveWord_iff,bin_ranked pres d hd,histogram_ranked pres d hd]
    omega
  have mem (j : ℕ) :
      j ∈ ((List.range ws.length).filter fun i => positiveWord (ws.getD i [])) ↔
      j ∈ ((Finset.range (Fintype.card V+1)).filter fun i => 0 < histogram t i) := by
    rw [List.mem_filter,List.mem_range,Finset.mem_filter,Finset.mem_range,← len]
    exact and_congr_right (hit j)
  exact le_antisymm (maxList_le fun j h => Finset.le_sup (f := id) ((mem j).mp h))
    (Finset.sup_le fun j h => le_maxList_of_mem ((mem j).mpr h))

omit [DecidableEq V] [Fintype V] in
theorem report_correct {P : Poset} {u : Term (Fin P.code.N) K}
    (pres : u.Presents true (Covers P.code.rel)) :
    let out := report (prepare u)
    out.1.map value = (List.range (P.code.N+1)).map (fun j =>
      (Finset.univ.filter fun S => Feasible (coversB P.code.rel) S ∧ cardRel S = j).card) ∧
    out.2 = jumpNumber P := by
  have : IsStrictOrder _ P.code.rel := P.isPoset
  obtain ⟨d,hd⟩ := coversB_labelable (lt := P.code.rel)
  have h : u.Presents true (fun x y => coversB P.code.rel x y = true) :=
    ⟨pres.1,pres.2.1,fun x y => (pres.2.2 x y).trans (coversB_eq_true P.code.rel).symm⟩
  simp only [report,prepare_card,top_ranked h d hd]
  refine ⟨?_,jump_eq (P := P) pres⟩
  simpa only [Fintype.card_fin] using bins_covers pres

end
end HasseJump.Extrema.Program
