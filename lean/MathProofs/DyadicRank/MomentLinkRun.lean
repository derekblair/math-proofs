import MathProofs.DyadicRank.MomentLinkStep
import MathProofs.DyadicRank.WalkRows

/-! Scan arcs in input order within each numbered row. The resulting
classes are closed under all arcs and refine every closed colouring.
Neither symmetry nor absence of loops is needed. -/
namespace DyadicRank.MomentLink
open Batch (bits)
open Route (Input)
open Sieve.Pinned.Discovery (Key expand_length ids mem_expand)
variable {n : ℕ} {t : Book n}

def scan : Book n → List (Key n) → Book n × ℕ
  | t, [] => (t,0)
  | t, e :: es =>
    let v := step t e.1 e.2
    let w := scan v.1 es
    (w.1,v.2+w.2)

structure Scanned (t : Book n) (es : List (Key n)) (w : Book n × ℕ) : Prop where
  good : Good w.1
  paid : potential t + w.2 ≤ potential w.1
  keep : ∀ x y, t.tag x = t.tag y → w.1.tag x = w.1.tag y
  join : ∀ e ∈ es, w.1.tag e.1 = w.1.tag e.2
  agree : ∀ f, Agrees t f → (∀ e ∈ es, f e.1 = f e.2) → Agrees w.1 f

theorem scan_spec (ht : Good t) (es : List (Key n)) : Scanned t es (scan t es) := by
  induction es generalizing t with
  | nil => exact ⟨ht,le_rfl,fun _ _ h => h,by simp,fun _ hf _ => hf⟩
  | cons e es ih =>
    have hv := step_joined ht e.1 e.2
    have hw := ih hv.good
    refine ⟨hw.good,?_,fun x y h => hw.keep x y (hv.keep x y h),?_,?_⟩
    · exact (Nat.add_assoc _ _ _).ge.trans
        ((Nat.add_le_add_right hv.paid _).trans hw.paid)
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | h
      · exact hw.keep _ _ hv.join
      · exact hw.join a h
    · intro f hf he
      exact hw.agree f (hv.agree f hf (he e List.mem_cons_self))
        (fun a h => he a (List.mem_cons_of_mem _ h))

def arcs (N : Input n) : List (Key n) := Sieve.Pinned.Discovery.expand N (List.finRange n)

theorem arcs_length (N : Input n) : (arcs N).length = Arena.entries N := by
  rw [arcs,expand_length _ _ (List.nodup_finRange n),ids,Arena.entries]

theorem mem_arcs (N : Input n) (x y : Fin n) : (x,y) ∈ arcs N ↔ y ∈ N x := by
  rw [arcs,mem_expand]
  exact ⟨fun h => h.2,fun h => ⟨List.mem_finRange x,h⟩⟩

def result (N : Input n) := scan (start n) (arcs N)
def name (N : Input n) := (result N).1.tag
def moves (N : Input n) := (result N).2

theorem edge (N : Input n) (x y : Fin n) (hy : y ∈ N x) : name N x = name N y :=
  (scan_spec (start_good n) (arcs N)).join (x,y) ((mem_arcs N x y).mpr hy)

theorem respects {N : Input n} {f : Fin n → Bool} (hc : MomentIsland.Closed N f)
    (x : Fin n) : f (name N x) = f x :=
  (scan_spec (start_good n) (arcs N)).agree f (fun _ => rfl)
    (fun e he => hc _ _ ((mem_arcs N e.1 e.2).mp he)) x

theorem moves_paid (N : Input n) : n + moves N ≤ n * bits n := by
  have h := scan_spec (start_good n) (arcs N)
  have hp := h.paid
  rw [initial] at hp
  exact hp.trans (fund h.good)

theorem moves_le (N : Input n) : moves N ≤ n * bits n :=
  (Nat.le_add_left _ _).trans (moves_paid N)

end DyadicRank.MomentLink
