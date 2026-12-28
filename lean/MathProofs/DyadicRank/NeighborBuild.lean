import MathProofs.DyadicRank.NeighborDirectory
import MathProofs.DyadicRank.LinkedSpace

/-! Make the neighbor index in one source sweep. The unread vertices
have fresh stamps, while every completed vertex already has its final
span. The two totals count different things on repeated raw arcs. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Neighbor
open Arena (narrow narrow_ok)
open Route (Input)
open Packed (headWidth vertex_fit)
open Linked (arcs)
open Finset
variable {n R : ℕ} {N : Input n}

theorem arcs_eq (N : Input n) : arcs N = ∑ x, (keep (N x)).length := by
  unfold arcs
  exact sum_congr rfl fun x _ => congrArg List.length (keys_keep N x)

theorem arcs_fit (N : Input n) : arcs N < 2^headWidth n := by
  have he : arcs N ≤ ∑ _x : Fin n, n :=
    sum_le_sum fun x _ => Linked.ids_le (keys_spec N x).1
  rw [sum_const,card_univ,Fintype.card_fin,Nat.nsmul_eq_mul] at he
  rw [headWidth,mul_comm 2,pow_mul]
  exact he.trans_lt (by simpa only [pow_two] using
    Nat.pow_lt_pow_left (vertex_fit n) (by decide : 2 ≠ 0))

structure Writer (n : ℕ) where
  dir : Directory n
  buf : Buffer n
  raw : ℕ

def view (w : Writer n) : Index n := ⟨w.dir,w.buf.data⟩

def initial (n : ℕ) : Writer n :=
  let z := narrow (headWidth n) 0
  ⟨Array.replicate n (z,z),⟨Array.replicate n (Fin.last n),#[],z⟩,0⟩

def place (R : ℕ) (N : Input n) (w : Writer n) (x : Fin n) : Writer n :=
  let u := ingest R x (N x) w.buf
  ⟨w.dir.setIfInBounds x.val (w.buf.pos,u.1.pos),u.1,w.raw+u.2⟩

structure Pending (N : Input n) (xs : List (Fin n)) (w : Writer n) : Prop where
  dir : w.dir.size = n
  marks : w.buf.marks.size = n
  cursor : w.buf.pos.val = w.buf.data.size
  room : w.buf.pos.val + (xs.map fun x => (keep (N x)).length).sum = arcs N
  count : w.raw + (xs.map fun x => (N x).length).sum = rawCount N
  fresh : ∀ x ∈ xs, Fresh w.buf.marks x
  done : ∀ x ∉ xs, Ready N (view w) x

theorem initial_pending (N : Input n) : Pending N (List.finRange n) (initial n) := by
  have hz := narrow_ok (headWidth n) 0 (by positivity)
  refine ⟨by simp [initial],by simp [initial],by simp [initial,hz],?_,?_,
    fun x _ => fresh_start x,fun x h => (h (List.mem_finRange x)).elim⟩
  · rw [← List.sum_toFinset _ (List.nodup_finRange n),ids,arcs_eq]
    simp only [initial,hz,zero_add]
  · rw [← List.sum_toFinset _ (List.nodup_finRange n),ids,rawCount]
    exact zero_add _

theorem Pending.next {x : Fin n} {xs : List (Fin n)} {w : Writer n}
    (h : Pending N (x::xs) w) (hx : x ∉ xs) (hr : FitsInput N R) :
    Pending N xs (place R N w x) := by
  have hc := h.room
  have hm := h.count
  rw [List.map_cons,List.sum_cons,← add_assoc] at hc hm
  have hp : w.buf.pos.val+(keep (N x)).length < 2^headWidth n :=
    (Nat.le_add_right _ _).trans_lt (hc.trans_lt (arcs_fit N))
  obtain ⟨hw,he⟩ := ingest_spec x (N x) w.buf (hr x) h.marks (h.fresh x List.mem_cons_self) hp
  refine ⟨by simp [place,h.dir],hw.size,?_,?_,?_,?_,?_⟩
  · simp only [place,hw.endPos,h.cursor,hw.size_data]
  · simp only [place,hw.endPos,hc]
  · simp only [place,he,hm]
  · intro z hz
    exact hw.fresh (fun e => hx (e ▸ hz)) (h.fresh z (List.mem_cons_of_mem x hz))
  · intro z hz
    simp only [Ready,view,place,bounds_set h.dir]
    by_cases e : z = x
    · subst z
      rw [ite_eq_left rfl]
      exact hw.stores h.cursor
    · rw [ite_eq_right e]
      have hold := h.done z (by simp [e,hz])
      exact Stores.extend hold hw.order

theorem Pending.finish {xs : List (Fin n)} {w : Writer n}
    (h : Pending N xs w) (hd : xs.Nodup) (hr : FitsInput N R) :
    Pending N [] (xs.foldl (place R N) w) := by
  induction xs generalizing w with
  | nil => exact h
  | cons x xs ih =>
    obtain ⟨hx,ht⟩ := List.nodup_cons.mp hd
    rw [List.foldl_cons]
    exact ih (h.next hx hr) ht

def build (R : ℕ) (N : Input n) :=
  let w := vertices (place R N) (initial n)
  (view w,w.raw)

structure Installed (N : Input n) (a : Index n) : Prop where
  dir : a.dir.size = n
  data : a.data.size = arcs N
  rows : ∀ x, Ready N a x

theorem build_spec (hr : FitsInput N R) :
    Installed N (build R N).1 ∧ (build R N).2 = rawCount N := by
  have h := (initial_pending N).finish (List.nodup_finRange n) hr
  simp only [build,vertices_spec]
  refine ⟨⟨h.dir,h.cursor.symm.trans ?_,fun x => h.done x (by simp)⟩,?_⟩
  · simpa only [List.map_nil,List.sum_nil,add_zero] using h.room
  · simpa only [List.map_nil,List.sum_nil,add_zero] using h.count

end DyadicRank.Sieve.Pinned.Discovery.Neighbor
