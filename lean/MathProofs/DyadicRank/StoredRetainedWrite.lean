import MathProofs.DyadicRank.StoredRetainedDouble

/-! Write the adjacency and permutation views in the same order used
by the two front-end readers. Count every occurrence, including repeats. -/
noncomputable section
namespace DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Archive.Retained
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
open Emit (serial Produced Sent)
open Label (source)
variable {n w s : ℕ} {b : Bank} {xs : List ℕ}

def write (w : ℕ) : ℕ → List ℕ → Bank → Sent
  | _, [], b => ⟨0,b,0⟩
  | s, x::xs, b =>
    let u := Double.word w s x b
    Emit.combine u (write w (s+w) xs u.bank)

theorem write_spec (hf : ∀ x ∈ xs, x < 2^w) (he : s+w*xs.length ≤ b.size) :
    Produced s w b 0 xs (write w s xs b) := by
  induction xs generalizing s b with
  | nil => exact Emit.empty ..
  | cons x xs ih =>
    rw [List.length_cons,Nat.mul_succ] at he
    have hu := Double.word_spec (dst := s) (b := b) (hf x List.mem_cons_self) (by omega)
    apply Double.prepend hu
    apply ih (fun y hy => hf y (List.mem_cons_of_mem _ hy))
    rw [hu.window.size]
    omega

def input (G : Route.Input n) (o : Order (Fin n)) :=
  serial (source G) (List.range n) ++ pos o.vertices

theorem input_length (G : Route.Input n) (o : Order (Fin n)) :
    (input G o).length = n+Arena.entries G+n := by
  rw [input,List.length_append,Double.source_size,pos,List.length_map,Arena.length_eq]

theorem input_bound (G : Route.Input n) (o : Order (Fin n))
    (hn : n < 2^w) (he : Arena.entries G < 2^w) : ∀ x ∈ input G o, x < 2^w := by
  have small (vs : List (Fin n)) (x : ℕ) (hx : x ∈ pos vs) : x < 2^w := by
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
    exact j.isLt.trans hn
  have aux (ys : List ℕ) : ∀ x ∈ serial (source G) ys, x < 2^w := by
    induction ys with
    | nil => simp [serial]
    | cons y ys ih =>
      intro x hx
      rw [serial,List.mem_cons,List.mem_append] at hx
      rcases hx with hx|hx|hx
      · rw [hx,source]
        split
        · rename_i h
          rw [pos,List.length_map]
          exact (Finset.single_le_sum (f := fun i => (G i).length)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨y,h⟩ : Fin n))).trans_lt he
        · exact Nat.two_pow_pos _
      · rw [source] at hx
        split at hx
        · exact small _ _ hx
        · contradiction
      · exact ih _ hx
  intro x hx
  exact (List.mem_append.mp hx).elim (aux _ x) (small o.vertices x)

end DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Archive.Retained
