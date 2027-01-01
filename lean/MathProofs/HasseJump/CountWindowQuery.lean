import MathProofs.HasseJump.CountWindowEmission

/-! # Full signed score queries from the raw binary input

All three entry points compute their own cover window and schedule.
The size parameter counts distinct cover sums, including infeasible
ones. No running time claim replaces that parameter by the number
of nonempty bins.
-/

namespace HasseJump.CountProgram.Window.Catalog
open HasseTreedepth Param
open Targets (signed)
open Binary (Word pairs value)
open SignedDecisions (Selection bit)
open PrefixRank (fiber)

def buildPacket (q : Request) : Packet := attach emitProgram q (generate q.1)

def counts (q : Request) (bits : Word) := histogram (buildPacket q) bits

abbrev Argument := ℕ × Bool × Word

def cursor (q : Request) (u : Argument) := indexed (buildPacket q) u.1 u.2.1 u.2.2

theorem buildPacket_eq (q : Request) :
    buildPacket q = trimmed q.1.1 (signed q.1.1.code.N q.1.2) (q.2.map Scores.decode) :=
  assemble emitProgram emitProgram_eq q

/-- Count distinct feasible required subsets for the original signed
weights, in request order, including duplicates and missing scores. -/
theorem counts_eq (q : Request) (bits : Word) :
    (counts q bits).map value =
      q.2.map fun z => (fiber bit (family q.1.1 (signed q.1.1.code.N q.1.2)
        (Scores.decode z)) (decisions q.1.1 bits)).card := by
  simp only [counts,buildPacket_eq,trimmed_counts,List.map_map,Function.comp_def]

theorem cursor_spec (q : Request) (j : ℕ) (hj : j < q.2.length) :
    let bits := fun S : Selection (Fin q.1.1.code.N) => (pairs q.1.1.code.N).map fun e => bit e S
    let rank := fun S => (cursor q (j,false,bits S)).2
    let recover := fun i => (cursor q (j,true,i)).1
    let F := family q.1.1 (signed q.1.1.code.N q.1.2) (Scores.decode q.2[j])
    (∀ S ∈ F, value (rank S) < F.card ∧ recover (rank S) = bits S) ∧
    ∀ i, value i < F.card → ∃ S ∈ F, value (rank S) = value i ∧ recover i = bits S := by
  have h := trimmed_index q.1.1 (signed q.1.1.code.N q.1.2) (q.2.map Scores.decode) j
    (by simpa only [List.length_map] using hj)
  simp only [cursor,buildPacket_eq,List.getElem_map] at h ⊢
  exact h

theorem extent_eq (q : Request) :
    extent q = q.1.1.code.N + csize q.1.2 + (windowOf q.1).card + csize q.2 := by
  exact congrArg (fun m => m + csize q.2) (Scores.measure_eq q.1)

theorem buildPacket_time (M : CostModel) :
    ∃ (t : Request → ℕ) (C e : ℕ), M.Runs buildPacket t ∧
      ∀ q, t q ≤ C * (Guarded.factor q.1.1 * (extent q + 1))^e :=
  attach_time pts_emitProgram

theorem run_time {M : CostModel} {A B : Type} [Code A] [Code B]
    {post : Packet × A → B} (p : PTS M post) :
    ∃ (t : Request × A → ℕ) (C e : ℕ),
      M.Runs (fun x : Request × A => post (buildPacket x.1,x.2)) t ∧
      ∀ x, t x ≤ C * (Guarded.factor x.1.1.1 * (extent x.1 + csize x.2 + 1))^e := by
  obtain ⟨t,C,e,run,bound⟩ := query_time pts_emitProgram emitProgram_eq p
  refine ⟨t,C,e,M.of_eq run ?_,bound⟩
  intro x
  exact congrArg (fun u => post (u,x.2)) (buildPacket_eq x.1)

theorem counts_time (M : CostModel) :
    ∃ (t : Request × Word → ℕ) (C e : ℕ),
      M.Runs (fun x : Request × Word => counts x.1 x.2) t ∧
      ∀ x, t x ≤ C * (Guarded.factor x.1.1.1 * (extent x.1 + csize x.2 + 1))^e :=
  run_time pts_histogram

theorem cursor_time (M : CostModel) :
    ∃ (t : Request × Argument → ℕ) (C e : ℕ),
      M.Runs (fun x : Request × Argument => cursor x.1 x.2) t ∧
      ∀ x, t x ≤ C * (Guarded.factor x.1.1.1 * (extent x.1 + csize x.2 + 1))^e :=
  run_time pts_indexed

end HasseJump.CountProgram.Window.Catalog
