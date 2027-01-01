import HasseFlowSite
import HasseFlowComparison

/-! Follow two placements backwards from a common continuation. Ordinary
steps can be prepended in lockstep. A distinguished block may additionally
record the indices it visited. No equality test on control labels is needed. -/
namespace HasseCounting.Stack

variable {K L M : Type} {P : Program K L} {Q : Program K M}
variable {p q r : Flow K} {c : Code K Bool} {s t u : Store K}

def Site.beginAt (a : Site P p) : L := p.entry a.addr a.next

variable [DecidableEq K]

theorem Site.takeYes (a : Site P (.test c p q)) (e : execute c s = (some true,t)) :
    Trace P (some a.beginAt) s (some a.yes.beginAt) t 1 :=
  .step ((congrArg (fun x => execute x s) (a.placed (.inl ()))).trans
    (execute_relabel_eq e)) .refl

theorem Site.takeNo (a : Site P (.test c p q)) (e : execute c s = (some false,t)) :
    Trace P (some a.beginAt) s (some a.no.beginAt) t 1 :=
  .step ((congrArg (fun x => execute x s) (a.placed (.inl ()))).trans
    (execute_relabel_eq e)) .refl

theorem Site.repeatStep (a : Site P (.loop c p)) (e : execute c s = (some true,t)) :
    Trace P (some a.beginAt) s (some a.loopBody.beginAt) t 1 :=
  .step ((congrArg (fun x => execute x s) (a.placed (.inl ()))).trans
    (execute_relabel_eq e)) .refl

/-- The history is the list of successful trial indices *before* a
pair of program counters. The common store includes the accumulator. -/
structure History (P : Program K L) (Q : Program K M) where
  holds : Option L → Option M → Store K → List ℕ → Prop
  back : ∀ {i j k l s t n xs}, Trace P i s j t n → Trace Q k s l t n →
    holds j l t xs → holds i k s xs

/-- Carry a run of the first flow so that a suffix can be recovered
from a previously proved bound on the entire sequential composition. -/
structure Tracks (H : History P Q) (a : Site P p) (b : Site Q q)
    (s t : Store K) (js : List ℕ) : Prop where
  run : ∃ n, Runs p s t n
  lift : ∀ xs, H.holds (some a.next) (some b.next) t (xs ++ js) →
    H.holds (some a.beginAt) (some b.beginAt) s xs

namespace Tracks
variable {H : History P Q} {js : List ℕ} {n : ℕ}

theorem sameTime {a : Site P p} {b : Site Q q}
    (left : Runs p s t n) (right : Runs q s t n) : Tracks H a b s t [] :=
  ⟨⟨n, left⟩, fun xs h => H.back (left.trace a.placed) (right.trace b.placed)
    (by rwa [List.append_nil] at h)⟩

theorem prepend {a : Site P (.seq r p)} {b : Site Q (.seq r q)}
    (first : RunsLE r s t n) (mid : Tracks H a.right b.right t u js) :
    Tracks H a b s u js := by
  obtain ⟨_, _, pre⟩ := first
  obtain ⟨_, run⟩ := mid.run
  exact ⟨⟨_, pre.seq run⟩, fun xs h =>
    H.back (pre.trace a.left.placed) (pre.trace b.left.placed) (mid.lift xs h)⟩

theorem append {a : Site P (.seq p r)} {b : Site Q (.seq q r)}
    (mid : Tracks H a.left b.left s t js) (last : RunsLE r t u n) :
    Tracks H a b s u js := by
  obtain ⟨_, _, post⟩ := last
  obtain ⟨_, run⟩ := mid.run
  exact ⟨⟨_, run.seq post⟩, fun xs h =>
    mid.lift xs (H.back (post.trace a.right.placed) (post.trace b.right.placed) h)⟩

theorem extend {a : Site P (.seq p r)} {b : Site Q (.seq q r)}
    (mid : Tracks H a.left b.left s t js) (whole : RunsLE (.seq p r) s u n) :
    Tracks H a b s u js := by
  obtain ⟨_, ⟨_, _, start⟩, last⟩ := whole.splitSeq
  obtain ⟨_, run⟩ := mid.run
  rw [start.same_end run] at last
  exact append mid last

theorem within {post : Flow K} {a : Site P (.seq r (.seq p post))}
    {b : Site Q (.seq r (.seq q post))} {v : Store K} {d : ℕ}
    (mid : Tracks H a.right.left b.right.left t u js) (first : RunsLE r s t d)
    (whole : RunsLE (.seq r (.seq p post)) s v n) :
    Tracks H a b s v js := by
  obtain ⟨_, ⟨_, _, start⟩, rest⟩ := whole.splitSeq
  obtain ⟨_, le, pre⟩ := first
  rw [start.same_end pre] at rest
  exact prepend (pre.le le) (extend mid rest)

theorem yes {a : Site P (.test c p r)} {b : Site Q (.test c q r)}
    (test : execute c s = (some true,t)) (hit : Tracks H a.yes b.yes t u js) :
    Tracks H a b s u js := by
  obtain ⟨_, run⟩ := hit.run
  exact ⟨⟨_, .yes test run⟩, fun xs h =>
    H.back (a.takeYes test) (b.takeYes test) (hit.lift xs h)⟩

/-- A rejected index extends the history by the empty list. The
successful indices occur in exactly the order of the loop. -/
theorem loop_of (a : Site P (.loop c p)) (b : Site Q (.loop c q))
    (n : ℕ) (U V : ℕ → Store K) (keep : ℕ → Bool) {T : Store K}
    (go : ∀ i < n, execute c (U i) = (some true, V i))
    (pass : ∀ i < n, Tracks H a.loopBody b.loopBody (V i) (U (i+1))
      (if keep i then [i] else []))
    (stop : execute c (U n) = (some false,T)) :
    Tracks H a b (U 0) T ((List.range n).filter keep) := by
  classical
  have left (i : ℕ) (hi : i < n) := (pass i hi).run
  choose cost run using left
  let f (i : ℕ) := if h : i < n then cost i h else 0
  refine ⟨⟨_, Runs.loop_of n U V f go (fun i hi => by simpa [f, hi] using run i hi) stop⟩, ?_⟩
  intro xs tail
  have back (m i : ℕ) (eq : i+m = n) :
      H.holds (some a.beginAt) (some b.beginAt) (U i) (xs ++ (List.range i).filter keep) := by
    induction m generalizing i with
    | zero =>
      rw [Nat.add_zero] at eq
      subst i
      exact H.back ((Runs.exit stop).trace a.placed) ((Runs.exit stop).trace b.placed) tail
    | succ m ih =>
      have hi : i < n := by omega
      have next := ih (i+1) (by omega)
      apply H.back (a.repeatStep (go i hi)) (b.repeatStep (go i hi))
      apply (pass i hi).lift
      rw [List.range_succ, List.filter_append, ← List.append_assoc] at next
      cases h : keep i <;> simp [h] at next ⊢ <;> exact next
  simpa using back n 0 (Nat.zero_add _)

end Tracks
end HasseCounting.Stack
