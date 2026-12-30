import MathProofs.HasseJump.ExpressionCoreTraceReduction

/-! # Only ambiguous supports require help

For a fixed l, try every trace on at most l names without any advice.
The resulting problem imposes a condition only on those supports of one
optimum for which *every* such trace has too many completions.
-/

namespace HasseJump.Clique.Search.Cores.Traces
open HasseTreedepth Param Finset Slots.Syntax
open Profiles (width target)
open Exterior (Guided Tapes Fast)
open Probe (cutRank)
open Cuts.Numeric (Masks code)

def short (n : ℕ) : ℕ → Masks
  | 0 => [[]]
  | l+1 =>
    let rows := short n l
    rows ++ (rows ×ˢ List.range n).map fun z => add n z.1 z.2

def automatic (l : ℕ) (p : Poset) : Hints :=
  let rows := short p.code.N l
  rows ×ˢ rows

theorem short_mem {n l : ℕ} (T : Finset (Fin n)) (small : T.card ≤ l) :
    code T ∈ short n l := by
  induction l generalizing T with
  | zero =>
    have len : (code T).length = 0 := by rw [Cuts.Numeric.code_length]; omega
    rw [List.length_eq_zero_iff.mp len]
    exact List.mem_cons_self
  | succ l ih =>
    rw [short]
    apply List.mem_append.mpr
    rcases eq_empty_or_nonempty T with e | ⟨x,m⟩
    · exact .inl (ih _ (by simp [e]))
    have le : (T.erase x).card ≤ l := by have := card_erase_add_one m; omega
    refine .inr (List.mem_map.mpr ⟨(code (T.erase x),x.val),
      List.mem_product.mpr ⟨ih _ le,List.mem_range.mpr x.isLt⟩,?_⟩)
    exact (add_eq _ x).trans (congrArg code (insert_erase m))

variable {M : CostModel}

theorem pts_short (l : ℕ) : PTS M fun n => short n l := by
  induction l with
  | zero => exact PTS.const _
  | succ l ih =>
    exact PTS.append' ih (PTS.map₂ (F := fun n (z : List ℕ × ℕ) => add n z.1 z.2)
      (PTS.product' ih (PTS.range' PTS.ident)) (pts_add PTS.fst PTS.snd.fst' PTS.snd.snd'))

theorem pts_automatic (l : ℕ) : PTS M (automatic l) := by
  have rows := (pts_posetCode.comp pts_N).comp (pts_short (M := M) l)
  exact PTS.product' rows rows

def Hard (p : Poset) (b l : ℕ) (S : Finset (Fin p.code.N)) :=
  ∀ T : Finset (Fin p.code.N), T.card ≤ l →
    b < (sides p (cutRank (target false p) S) T (T ∩ S)).card

section
variable {p : Poset} {b l : ℕ} {S : Finset (Fin p.code.N)} {L : Hints}

theorem easy (h : ¬ Hard p b l S) : Identifies p b (automatic l p) S := by
  unfold Hard at h
  push Not at h
  obtain ⟨T,small,cap⟩ := h
  exact ⟨T,List.mem_cons_of_mem _ (List.mem_product.mpr
    ⟨short_mem _ small,short_mem _ ((card_le_card inter_subset_left).trans small)⟩),cap⟩

theorem extend_hints (h : Hard p b l S → Identifies p b L S) :
    Identifies p b (automatic l p ++ L) S := by
  by_cases hard : Hard p b l S
  · obtain ⟨T,m,a⟩ := h hard
    exact ⟨T,(List.mem_cons.mp m).elim (fun e => List.mem_cons.mpr (.inl e))
      (fun z => List.mem_cons_of_mem _ (List.mem_append_right _ z)),a⟩
  obtain ⟨T,m,a⟩ := easy hard
  exact ⟨T,List.mem_append_left L m,a⟩

end

variable (d : Bool) (e l : ℕ) {p : Poset}

def Help (M : CostModel) (A : Poset → Prop) :=
  ∃ H : Poset → Hints, Fast M d A H ∧ ∀ q, A q →
    ∃ t : Term (Fin q.code.N) (Fin (width d q)), t.Presents d (target d q) ∧
      Guided (fun S => Hard q (allowance d e q) l S →
        Identifies q (allowance d e q) (H q) S) t

theorem help_iff (M : CostModel) (A : Poset → Prop) :
    Tapes M d A id ↔ Help d e l M A := by
  rw [trace_iff d e M A]
  constructor
  · rintro ⟨H,gen,ok⟩
    refine ⟨H,gen,fun q hq => ?_⟩
    obtain ⟨t,pres,g⟩ := ok q hq
    exact ⟨t,pres,g.mono (fun _ m _ => m)⟩
  rintro ⟨H,gen,ok⟩
  have autoCost := (Exterior.fast_input M d A).post (pts_automatic l)
  have join : PTS M fun z : Hints × Hints => z.1 ++ z.2 := PTS.append' PTS.fst PTS.snd
  refine ⟨_,(autoCost.pair gen).post join,fun q hq => ?_⟩
  obtain ⟨t,pres,g⟩ := ok q hq
  exact ⟨t,pres,g.mono fun _ m => extend_hints m⟩

def remains := Reduced (screen d e natural (automatic l))

theorem unrestricted (M : CostModel) :
    Tapes M d (fun _ => True) id ↔ Help d e l M (remains d e l) :=
  (reduction (screen_sound d e natural (automatic l))
    (screen_time d e natural (automatic l) (natural_time d M)
      ((Exterior.fast_input M d (fun _ => True)).post (pts_automatic l)))).trans
        (help_iff d e l M _)

theorem no_easy_three (h : remains d e l p) {t : Term (Fin p.code.N) (Fin 3)}
    (pres : t.Presents d (target d p)) :
    ¬ Guided (fun S => ¬ Hard p (allowance d e p) l S) t :=
  fun g => (survivor d e natural (automatic l) p h).2.2.2.2 ⟨t,pres,g.mono fun _ m => easy m⟩

def Easy (q : Poset) :=
  ∃ t : Term (Fin q.code.N) (Fin (width d q)), t.Presents d (target d q) ∧
    Guided (fun S => ¬ Hard q (allowance d e q) l S) t

theorem easy_exact (M : CostModel) : Tapes M d (Easy d e l) id := by
  refine (help_iff d e l M _).mpr ⟨fun _ => [],
    (Exterior.fast_input M d _).post (PTS.const []),?_⟩
  rintro q ⟨t,pres,g⟩
  exact ⟨t,pres,g.mono fun _ m hard => (m hard).elim⟩

end HasseJump.Clique.Search.Cores.Traces
