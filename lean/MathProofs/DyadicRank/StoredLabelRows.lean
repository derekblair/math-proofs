import MathProofs.DyadicRank.StoredLabelReplace
import MathProofs.DyadicRank.StoredRawHost

/-! Read a length, preserve that header and overwrite just its
payload. The next header is beyond the write window. -/
noncomputable section
namespace DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Label
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window fetch fetch_probes)
open Lookup (Packed)
open Pool (ptr)

variable {n tab w src : ℕ} {o : Order (Fin n)} {xs : List ℕ} {b : Bank}

def source (G : Route.Input n) : Rows := fun x =>
  if h : x < n then pos (G ⟨x,h⟩) else []

def shuffled (o : Order (Fin n)) (G : Route.Input n) : Rows := fun x =>
  if h : x < n then pos (G (vertex o ⟨x,h⟩)) else []

theorem volume_eq (G : Route.Input n) (o : Order (Fin n)) (xs : List ℕ) :
    volume (shuffled o G) xs = volume (Raw.positioned o G) xs := by
  have h (x) : (shuffled o G x).length = (Raw.positioned o G x).length := by
    unfold shuffled Raw.positioned
    split <;> simp [pos]
  simp only [volume,h]

theorem serial_eq (G : Route.Input n) (o : Order (Fin n)) :
    Emit.serial (source G) (pos o.vertices) =
      Emit.serial (shuffled o G) (List.range n) := by
  have h (vs : List (Fin n)) : Emit.serial (source G) (pos (vs.map (vertex o))) =
      Emit.serial (shuffled o G) (pos vs) := by
    induction vs with
    | nil => rfl
    | cons x xs ih =>
      change Emit.serial (source G) ((vertex o x).val :: pos (xs.map (vertex o))) =
        Emit.serial (shuffled o G) (x.val :: pos xs)
      rw [Emit.serial,Emit.serial,ih,source,shuffled,dite_eq_left (vertex o x).isLt,
        dite_eq_left x.isLt]
  specialize h (List.finRange n)
  rwa [pos_finRange,vertex_list] at h

set_option maxHeartbeats 900000 in
theorem rows_spec {G : Route.Input n} (ht : Table o tab w b)
    (hp : Packed src w b (Emit.serial (shuffled o G) xs))
    (hx : ∀ x ∈ xs, x < n) (hd : tab+w*n ≤ src)
    (hr : src+w*(Emit.serial (shuffled o G) xs).length ≤ b.size) :
    let z := relabel tab w xs.length src b
    Window src (src+w*(Emit.serial (shuffled o G) xs).length) b z.1 ∧
      Packed src w z.1 (Emit.serial (Raw.positioned o G) xs) ∧
      z.2 = w*(xs.length+3*volume (shuffled o G) xs) := by
  induction xs generalizing src b with
  | nil => exact ⟨Window.refl ..,by simp [Emit.serial,Packed],by simp [volume,relabel]⟩
  | cons x xs ih =>
    let js := G (vertex o ⟨x,hx x List.mem_cons_self⟩)
    have h₁ : shuffled o G x = pos js := dite_eq_left (hx x List.mem_cons_self)
    have h₂ : Raw.positioned o G x = js.map (fun y => o.vertices.idxOf y) :=
      dite_eq_left (hx x List.mem_cons_self)
    have h₃ : (pos js).length = js.length := List.length_map _
    rw [Emit.serial,h₁,h₃] at hp
    obtain ⟨he,hs⟩ := Emit.packed_cons.mp hp
    obtain ⟨hu,hv⟩ := Emit.packed_append.mp hs
    rw [h₃] at hv
    rw [Emit.serial,h₁,List.length_cons,List.length_append,h₃,Nat.mul_succ,Nat.mul_add] at hr
    obtain ⟨wu,pu,cu⟩ := replace_spec ht hu (by omega) (by omega)
    obtain ⟨wv,pv,cv⟩ := ih (ht.keep wu (by omega)) (hv.keep wu (.inr le_rfl))
      (fun y hy => hx y (List.mem_cons_of_mem x hy)) (by omega) (by rw [wu.size]; omega)
    have e := (wu.widen le_rfl (Nat.le_add_right ..)).trans
      (wv.widen (Nat.le_add_right ..) le_rfl)
    have hl : volume (shuffled o G) (x :: xs) = js.length + volume (shuffled o G) xs := by
      simp only [volume,List.map_cons,List.sum_cons,h₁,h₃]
    simp only [List.length_cons,relabel,he,fetch_probes,Emit.serial,h₁,h₂,h₃,
      List.length_map,List.length_append,hl]
    refine ⟨e.widen (Nat.le_add_right ..) ?_,Emit.packed_cons.mpr ⟨?_,?_⟩,?_⟩
    · rw [Nat.mul_succ,Nat.mul_add]
      omega
    · exact (congrArg Fin.val (e.read (k := src) (w := w) (.inl le_rfl))).trans he
    · rw [Emit.packed_append,List.length_map]
      exact ⟨pu.keep wv (.inl (by rw [List.length_map])),pv⟩
    · rw [cu,cv]
      ring

end DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Label
