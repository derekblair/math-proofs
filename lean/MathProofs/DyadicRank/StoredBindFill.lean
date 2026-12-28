import MathProofs.DyadicRank.StoredBindLayout

/-! Emit each auxiliary once, using higher destinations as temporary
storage. The next emission preserves every completed result. -/
namespace DyadicRank.StoredBind
open Tape Tape.Formula Tape.Ram
open StoredSynth (emitTo emitTo_eq)
variable {n k : ℕ} {I R : Type} [CommRing R]

def fill (k : ℕ) (f : Aux n → Formula I) :
    List (Aux n) → Code (File I k) → Code (File I k)
  | [], tail => tail
  | a::xs, tail => emitTo k (f a) (index a) (fill k f xs tail)

theorem fill_spec (f : Aux n → Formula I) (hf : ∀ a, SimpleFormula (f a))
    (xs : List (Aux n)) (tail : Code (File I k)) (ht : SimpleCode tail) :
    SimpleCode (fill k f xs tail) ∧
      (fill k f xs tail).length = (xs.map fun a => (f a).size).sum + tail.length := by
  induction xs with
  | nil => exact ⟨ht,(Nat.zero_add _).symm⟩
  | cons a xs ih =>
    rw [fill,emitTo_eq,List.length_append,emit_length,ih.2,
      List.map_cons,List.sum_cons,Nat.add_assoc]
    exact ⟨(simple_emit _ _ _ (hf a)).append ih.1,rfl⟩

theorem fill_run [DecidableEq I] (f : Aux n → Formula I)
    (hk : ∀ a, index a + (f a).peak ≤ k)
    (xs : List (Aux n)) (ho : xs.Pairwise (fun a b => index a < index b))
    (x : File I k → R) :
    ∃ y : File I k → R,
      (∀ t, run (fill k f xs t) x = run t y) ∧
      (∀ i, y (.inl i) = x (.inl i)) ∧
      (∀ j, (∀ a ∈ xs, j < index a) → y (slot I k j) = x (slot I k j)) ∧
      ∀ a ∈ xs, y (slot I k (index a)) = value (fun i => x (.inl i)) (f a) := by
  induction xs generalizing x with
  | nil => exact ⟨x,fun _ => rfl,fun _ => rfl,fun _ _ => rfl,by simp⟩
  | cons a xs ih =>
    obtain ⟨ha,hs⟩ := List.pairwise_cons.mp ho
    let u := run (emit k (f a) (index a)) x
    obtain ⟨hv,hi,hj⟩ := emit_spec k (f a) (index a) x (hk a)
    obtain ⟨y,ht,hy,hz,he⟩ := ih hs u
    refine ⟨y,?_,fun i => (hy i).trans (hi i),?_,?_⟩
    · intro t
      rw [fill,emitTo_eq,run_append]
      exact ht t
    · intro j hl
      exact (hz j (fun b hb => hl b (List.mem_cons_of_mem _ hb))).trans
        (hj j (hl a List.mem_cons_self))
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact (hz _ ha).trans hv
      · exact (he b hb).trans (congrArg (fun v => value v (f b)) (funext hi))

end DyadicRank.StoredBind
