import HassePackedPower
import HasseGuidedBand
import HasseAffineStep

/-! One saved label and affine file per band. A point query executes
the requested compiled instruction on its reconstructed input. -/
namespace HasseCounting.Stack.Replay.Batch
open Actions

structure BandView (K L : Type) where
  label : L
  source : File K
  band : Band

variable {K L : Type} [DecidableEq K] {P : Program K L} {l : L}
  {pc : Option L} {v : File K} {s t : Store K} {ds : Path K}

def BandView.shot (x : BandView K L) (P : Program K L) (i j : ℕ) : Shot K L :=
  expose P x.label (columnFile x.source (wordPath (P x.label) x.band.2) i j)

def BandView.edges (x : BandView K L) (P : Program K L) (i : ℕ) :=
  (List.range (x.band.1.size i)).map fun j => (x.shot P i j).edge

theorem exposed_link (src : memory v 0 = s) (step : Effect (P l) s t pc ds) :
    Linked P (cfg (some l) s) [(expose P l v).edge] (cfg pc t) := by
  subst s
  have same := (expose_step P l v).1
  change some (Turing.TM2.stepAux (compile (P l)) none (memory v 0)) =
    some (expose P l v).edge.2 at same
  rw [compile_exact,step.1] at same
  exact ⟨rfl,(expose_step P l v).1,(Option.some.inj same).symm⟩

private theorem chain {n : ℕ} (f : ℕ → Edge K L) (u : ℕ → Store K)
    (ret : n = 1 ∨ pc = some l)
    (one : ∀ j < n, Linked P (cfg (some l) (u j)) [f j] (cfg pc (u (j+1)))) :
    Linked P (cfg (some l) (u 0)) ((List.range n).map f) (cfg pc (u n)) := by
  rcases ret with rfl | rfl
  · exact one 0 Nat.zero_lt_one
  · induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ,List.map_append,List.map_singleton]
      exact (ih fun j lt => one j (by omega)).append (one n (by omega))

theorem readBand_edges {eq : MatchPC L} {m : ℕ} {b : Band} {r : Position K L}
    (ok : readBand P eq m l v b = some r) (i : ℕ) (le : i ≤ m) :
    Linked P (cfg (some l) (memory v i)) ((BandView.mk l v b).edges P i)
      (cfg r.1 (memory r.2 i)) := by
  obtain ⟨a,z⟩ := b
  simp only [readBand] at ok
  split at ok
  · rename_i pos
    rw [compiledIssue_eq P l m a v (Span.pos pos (Nat.zero_le m))] at ok
    cases h : issue m a (P l) v with
    | none => rw [h] at ok; contradiction
    | some x =>
      obtain ⟨j,u,d⟩ := x
      rw [h] at ok
      dsimp only at ok
      split at ok
      · rename_i accept
        cases ok
        have route : wordPath (P l) z = d := by
          have path := accept.1
          rw [checked_path] at path
          split at path
          · rename_i same
            rw [same,word_path]
            exact Option.some.inj path
          · contradiction
        have ret : a.size i = 1 ∨ j = some l := by
          rcases accept.2 with rfl | yes
          · left; simp [Span.size,Span.val,Span.one]
          · exact Or.inr (back_eq yes)
        obtain ⟨last,steps⟩ := power_frames (issue_frames le (Span.pos pos le) (P l) h)
          (fun more => issue_distinct more (P l) h)
        let us := fun k => power k d (memory v i)
        let f := fun k => ((BandView.mk l v (a,z)).shot P i k).edge
        have all := chain (P := P) f us ret (fun k lt =>
          exposed_link (v := columnFile v (wordPath (P l) z) i k) (s := power k d (memory v i))
            (by rw [route,columnFile_eq]) (steps k lt))
        unfold us at all
        rw [power_zero,last] at all
        exact all
      · contradiction
  · contradiction

end HasseCounting.Stack.Replay.Batch
