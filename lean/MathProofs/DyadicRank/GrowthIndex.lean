import MathProofs.DyadicRank.GrowthInput

/-! Keep the absolute span directory across block replacements.
Every prefix of the actual vertex sweep agrees with the compact
writer on positions, raw count and live keys. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Growth
open Arena (narrow narrow_ok)
open Neighbor (Directory Pending vertices vertices_spec)
open Packed (headWidth)
open Route (Input)
variable {n : ℕ} {N : Input n}

structure Writer (n : ℕ) where
  dir : Directory n
  row : Row n

def initial (n : ℕ) : Writer n :=
  let z := narrow (headWidth n) 0
  ⟨Array.replicate n (z,z),⟨Array.replicate n (Fin.last n),start _ _,z,0⟩⟩

def place (N : Input n) (w : Writer n) (x : Fin n) : Writer n :=
  let r := (N x).foldl (accept x) w.row
  ⟨w.dir.setIfInBounds x.val (w.row.pos,r.pos),r⟩

def build (N : Input n) := vertices (place N) (initial n)

structure Matches (w : Writer n) (v : Neighbor.Writer n) : Prop where
  dir : w.dir = v.dir
  row : Aligned w.row (v.buf,v.raw)

variable {w : Writer n} {v : Neighbor.Writer n} {x : Fin n} {xs : List (Fin n)}

theorem initial_matches (n : ℕ) : Matches (initial n) (Neighbor.initial n) :=
  ⟨rfl,⟨rfl,start_holds _ _,rfl,narrow_ok _ 0 (by positivity),rfl⟩⟩

theorem row_prefix (h : Matches w v) (hp : Pending (Forward.mirror N) (x::xs) v)
    (hx : x ∉ xs) (ys zs : List (Fin n)) (he : N x = ys ++ zs) :
    Aligned (ys.foldl (accept x) w.row) (ys.foldl (Forward.accept x) (v.buf,v.raw)) :=
  fold_spec h.row x ys ((Forward.prefix_sizes hp hx ys zs he).2.trans_lt (Neighbor.arcs_fit N))

theorem place_spec (h : Matches w v) (hp : Pending (Forward.mirror N) (x::xs) v)
    (hx : x ∉ xs) : Matches (place N w x) (Forward.place N v x) := by
  have hr := row_prefix h hp hx (N x) [] (List.append_nil _).symm
  refine ⟨?_,hr⟩
  simp only [place,Forward.place,h.dir,h.row.pos,hr.pos]

theorem rows_spec (ys : List (Fin n)) (hd : (ys ++ xs).Nodup)
    (hp : Pending (Forward.mirror N) (ys ++ xs) v) (h : Matches w v) :
    Matches (ys.foldl (place N) w) (ys.foldl (Forward.place N) v) := by
  induction ys generalizing w v with
  | nil => exact h
  | cons y ys ih =>
    rw [List.cons_append,List.nodup_cons] at hd
    rw [List.cons_append] at hp
    rw [List.foldl_cons,List.foldl_cons]
    exact ih hd.2 (Forward.pending_next hp hd.1) (place_spec h hp hd.1)

theorem build_spec (N : Input n) :
    Matches (build N) (vertices (Forward.place N) (Neighbor.initial n)) := by
  rw [build,vertices_spec,vertices_spec]
  exact rows_spec (N := N) (xs := []) (List.finRange n)
    (by simpa only [List.append_nil] using List.nodup_finRange n)
    (by simpa only [List.append_nil] using Neighbor.initial_pending (Forward.mirror N)) (initial_matches n)

end DyadicRank.Sieve.Pinned.Discovery.Growth
