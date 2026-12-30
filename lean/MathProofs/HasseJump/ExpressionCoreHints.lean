import MathProofs.HasseJump.ExpressionCoreRankDegree
import MathProofs.HasseJump.ExpressionCoreCombined

/-! # Recovering supports from partial membership information

For each pair of terminal lists try every possible rank. In particular
the generator need not know a palette, an actual rank or which trace
goes with which subterm. A single ambiguous entry does not spoil other
entries or even other rank thresholds for the same entry.
-/

namespace HasseJump.Clique.Search.Cores.Traces
open HasseTreedepth Param Finset Slots.Syntax
open Cuts.Numeric (Masks code)
open Exterior (Fast Guided Listed AdmitsOn Tapes)
open Probe (cutRank)
open Profiles (target width)

abbrev Hints := List Hint

def completeHints (p : Poset) (b : ℕ) (L : Hints) : Masks :=
  ((List.range (p.code.N+1)) ×ˢ (([],[]) :: L)).flatMap fun z => enumerate p z.1 b z.2

/-- Only count completions up to the actual cut rank of this support. -/
def Identifies (p : Poset) (b : ℕ) (L : Hints) (S : Finset (Fin p.code.N)) :=
  ∃ T, (code T,code (T ∩ S)) ∈ (([],[]) :: L) ∧
    (sides p (cutRank (target false p) S) T (T ∩ S)).card ≤ b

variable {p : Poset} {b : ℕ} {L : Hints} {S : Finset (Fin p.code.N)}

theorem recover (pos : 0 < b) (hit : Identifies p b L S) :
    Listed (completeHints p b L) S := by
  obtain ⟨T,h,small⟩ := hit
  have rank := (Probe.rank_le_load (target false p) S).trans (Cuts.load_le _ _)
  have size := rank.trans ((card_le_univ S).trans_eq (Fintype.card_fin _))
  exact List.mem_flatMap.mpr ⟨(_,code T,code (T ∩ S)),List.mem_product.mpr
    ⟨List.mem_range.mpr (Nat.lt_succ_of_le size),h⟩,
    (enumerate_iff inter_subset_left pos).mpr ⟨mem_sides.mpr ⟨rfl,le_rfl⟩,small⟩⟩

theorem no_hint (few : mass p (cutRank (target false p) S) ≤ b) :
    Identifies p b L S := by
  have empty : code (∅ : Finset (Fin p.code.N)) = [] :=
    List.length_eq_zero_iff.mp (by rw [Cuts.Numeric.code_length,card_empty])
  refine ⟨∅,?_,?_⟩
  · rw [empty_inter,empty]
    exact List.mem_cons_self
  rwa [empty_inter]

theorem pins (pos : 0 < b) (m : (List.range p.code.N,code S) ∈ L) :
    Identifies p b L S := by
  refine ⟨univ,?_,?_⟩
  · rw [Cuts.Numeric.full,univ_inter]
    exact List.mem_cons_of_mem _ m
  have sub : sides p (cutRank (target false p) S) univ (univ ∩ S) ⊆ {S} := by
    intro A h
    have e := (mem_sides.mp h).1
    rw [univ_inter,univ_inter] at e
    exact mem_singleton.mpr e
  exact (card_le_card sub).trans ((card_singleton S).le.trans pos)

theorem pts_completeHints {M : CostModel} {A : Type} [Code A] {P : A → Poset} {B : A → ℕ}
    {H : A → Hints} (a : PTS M P) (b : PTS M B) (h : PTS M H) :
    PTS M fun x => completeHints (P x) (B x) (H x) := by
  have ends := PTS.range' (((a.comp pts_posetCode).comp pts_N).add (PTS.const 1))
  exact PTS.flatMap₂ (F := fun x (z : ℕ × Hint) => enumerate (P x) z.1 (B x) z.2)
    (PTS.product' ends (PTS.cons' (PTS.const ([],[])) h))
    (pts_enumerate (pts_up a) PTS.snd.fst' (pts_up b) PTS.snd.snd')

variable (d : Bool) (e : ℕ)

theorem positive (q : Poset) : 0 < allowance d e q :=
  Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (Nat.succ_pos _))

def partialGuide (H : Poset → Hints) (q : Poset) :=
  completeHints q (allowance d e q) (H q)

theorem partial_time {M : CostModel} {A : Poset → Prop} {H : Poset → Hints}
    (h : Fast M d A H) : Fast M d A (partialGuide d e H) := by
  have step : PTS M fun q : Poset × ℕ × Hints => completeHints q.1 q.2.1 q.2.2 :=
    pts_completeHints PTS.fst PTS.snd.fst' PTS.snd.snd'
  have cost := restrict_fast (A := A) (allowance_time d e M) (fun _ _ => trivial)
  exact ((Exterior.fast_input M d A).pair (cost.pair h)).post step

def CoversTerm (q : Poset) (L : Hints) (k : ℕ) :=
  ∃ t : Term (Fin q.code.N) (Fin k), t.Presents d (target d q) ∧
    Guided (Identifies q (allowance d e q) L) t

theorem hinted {H : Poset → Hints} {k : ℕ} (h : CoversTerm d e p (H p) k) :
    AdmitsOn d p (partialGuide d e H p) k := by
  obtain ⟨t,pres,g⟩ := h
  exact ⟨t,g.mono (fun _ a => recover (positive d e p) a),pres⟩

def TraceProblem (M : CostModel) (A : Poset → Prop) :=
  ∃ H : Poset → Hints, Fast M d A H ∧ ∀ q, A q → CoversTerm d e q (H q) (width d q)

theorem trace_iff (M : CostModel) (A : Poset → Prop) :
    Tapes M d A id ↔ TraceProblem d e M A := by
  constructor
  · intro h
    obtain ⟨D,gen,good⟩ := h.orders.guides
    let f := fun q : Poset × Masks => q.2.map (fun s => (List.range q.1.code.N,s))
    have cost : PTS M f := PTS.map₂ (F := fun q : Poset × Masks => fun s =>
      (List.range q.1.code.N,s)) PTS.snd
      ((PTS.range' ((PTS.fst.fst'.comp pts_posetCode).comp pts_N)).pair PTS.snd)
    refine ⟨_,((Exterior.fast_input M d A).pair gen).post cost,fun q hq => ?_⟩
    obtain ⟨t,g,pres⟩ := good q hq
    exact ⟨t,pres,g.mono fun _ m => pins (positive d e q) (List.mem_map.mpr ⟨_,m,rfl⟩)⟩
  rintro ⟨H,gen,good⟩
  exact Exterior.Guides.tapes ⟨_,partial_time d e gen,fun q hq =>
    hinted d e (H := H) (good q hq)⟩

end HasseJump.Clique.Search.Cores.Traces
