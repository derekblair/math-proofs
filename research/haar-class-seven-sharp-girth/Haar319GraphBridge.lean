import Haar319Roster

namespace Haar319
namespace GraphBridge

variable {S : Type} (step : S → Fin 3 → S)

/-- A list of subsequent vertices, with the individual port choices. -/
inductive Trace : S → List S → List (Fin 3) → Prop
  | nil (u : S) : Trace u [] []
  | cons (u : S) (i : Fin 3) (xs : List S) (w : List (Fin 3))
      (tail : Trace (step u i) xs w) : Trace u (step u i :: xs) (i :: w)

def Path : S → List S → Prop
  | _, [] => True
  | u, v :: vs => (∃ i, step u i = v) ∧ Path v vs

theorem trace_exists (u : S) (xs : List S) (h : Path step u xs) :
    ∃ w, Trace step u xs w := by
  induction xs generalizing u with
  | nil => exact ⟨[], .nil _⟩
  | cons v vs ih =>
    obtain ⟨⟨i, e⟩, ht⟩ := h
    obtain ⟨w, hw⟩ := ih v ht
    subst v
    exact ⟨i :: w, .cons u i vs w hw⟩

theorem trace_length {u : S} {xs : List S} {w : List (Fin 3)}
    (h : Trace step u xs w) : w.length = xs.length := by
  induction h <;> simp_all

theorem trace_endpoint {u : S} {xs : List S} {w : List (Fin 3)}
    (h : Trace step u xs w) :
    w.foldl step u = xs.foldl (fun _ v => v) u := by
  induction h <;> simp_all

theorem trace_nonbacktracking
    (inv : ∀ (u : S) (i : Fin 3), step (step u i) i = u)
    {u : S} {xs : List S} {w : List (Fin 3)}
    (h : Trace step u xs w) (nd : (u :: xs).Nodup) :
    Haar319.nonbacktracking w = true := by
  induction h with
  | nil => rfl
  | cons u i xs w tail ih =>
    have ht := ih (List.nodup_cons.mp nd).2
    cases tail with
    | nil => rfl
    | cons _ j ys v hr =>
      have ne : i ≠ j := by
        intro he
        subst j
        exact (List.nodup_cons.mp nd).1 (by simp [inv])
      simpa [Haar319.nonbacktracking, ne] using ht

theorem trace_vertices_unique {u : S} {xs ys : List S} {w : List (Fin 3)}
    (h : Trace step u xs w) (hh : Trace step u ys w) : xs = ys := by
  induction h generalizing ys with
  | nil => cases hh; rfl
  | cons u i xs w h ih =>
    cases hh with
    | cons _ _ ys _ hy => exact congrArg (List.cons (step u i)) (ih hy)

theorem fold_comm (f : S → S)
    (comm : ∀ v i, f (step v i) = step (f v) i) (u : S)
    (w : List (Fin 3)) : f (w.foldl step u) = w.foldl step (f u) := by
  induction w generalizing u with
  | nil => rfl
  | cons i w ih =>
    simpa only [List.foldl_cons, comm] using ih (step u i)

/-- Two simple distinct arms around a cycle cannot have a common endpoint
when their common length is at most the checked word height. The shift
normalizes the first vertex to the specific start used by the certificate. -/
theorem no_short_simple_arms
    (inv : ∀ (u : S) (i : Fin 3), step (step u i) i = u)
    (start u : S) (shift : S → S)
    (comm : ∀ v i, shift (step v i) = step (shift v) i)
    (origin : shift u = start) (height : Nat)
    (uniq : ∀ A B : List (Fin 3), A.length = height → B.length = height →
      Haar319.nonbacktracking A = true → Haar319.nonbacktracking B = true →
      A.foldl step start = B.foldl step start → A = B)
    (xs ys : List S) (len : xs.length = ys.length) (bound : xs.length ≤ height)
    (px : Path step u xs) (py : Path step u ys)
    (nx : (u :: xs).Nodup) (ny : (u :: ys).Nodup)
    (endpoints : xs.foldl (fun _ v => v) u = ys.foldl (fun _ v => v) u) :
    xs = ys := by
  obtain ⟨a, ha⟩ := trace_exists step u xs px
  obtain ⟨b, hb⟩ := trace_exists step u ys py
  have ep : a.foldl step start = b.foldl step start := by
    have he := congrArg shift ((trace_endpoint step ha).trans
      (endpoints.trans (trace_endpoint step hb).symm))
    simpa only [fold_comm step shift comm, origin] using he
  have ab := Haar319.shorter_injective step start height xs.length bound uniq a b
    (trace_length step ha) ((trace_length step hb).trans len.symm)
    (trace_nonbacktracking step inv ha nx) (trace_nonbacktracking step inv hb ny) ep
  subst b
  exact trace_vertices_unique step ha hb

#print axioms trace_nonbacktracking
#print axioms no_short_simple_arms

end GraphBridge
end Haar319
