import MathProofs.DyadicRank.StoredPoolTree

/-! A uniform price for the complete family of local factor
calls at one prime on either positioned host. -/
noncomputable section
namespace DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Pool
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
open Lookup (Packed)

open Batch (bits)
open Project (scale)

def aggregate (q w : ℕ) (s : Shape) (N : Rows) :=
  let h := Nat.clog 2 s.n
  totalPrice q w h N h (List.range s.n)

variable {s : Shape} {N : Rows} {r n : ℕ}

theorem aggregate_le (q w : ℕ) [Fact q.Prime] (hr : 1 ≤ r)
    (hb : Siblings s.n (Raw.compact N) r) (hv : volume N (List.range s.n) ≤ s.e) :
    aggregate q w s N ≤ 225*w*scale s r*s.logSize^3 := by
  let h := Nat.clog 2 s.n
  have hx : (List.range s.n).length ≤ 2^h := by
    rw [List.length_range]
    exact Nat.le_pow_clog (by decide) s.n
  have hp := generated_le q (Raw.compact_simple N (List.range s.n)) hb
  have ht := totalPrice_le hr (le_refl h) hx hp (le_refl (bits (volume N (List.range s.n)))) w
  rw [List.length_range] at ht
  have hh : h+2 ≤ s.logSize := s.data_le.2.2.2
  exact ht.trans ((Nat.mul_le_mul (show h ≤ s.logSize by omega) (Nat.mul_le_mul
    (show 3*(h+1)+3 ≤ 3*s.logSize by omega) (Project.allowance_le hr hv w))).trans_eq (by ring))

variable (o : Order (Fin n)) (G : Route.Input n) (a : Fin n)

theorem both_hosts (M p q w : ℕ) [Fact q.Prime] (hr : 1 ≤ r)
    (hb : DyadicRank.bounded (Sparse.host G) r (depth o) o.vertices) :
    let s : Shape := ⟨n,Arena.entries G,M,p⟩
    let t := enlarged G M p
    aggregate q w s (Raw.positioned o G) ≤ 225*w*scale s r*s.logSize^3 ∧
      aggregate q w t (Raw.expanded o G a) ≤ 225*w*scale t r*t.logSize^3 := by
  intro s t
  exact ⟨aggregate_le (s := s) q w hr (Raw.positioned_bound o G hb)
    (Raw.positioned_volume o G).le,aggregate_le (s := t) q w hr
      (Raw.expanded_bound o G a hr hb) (Raw.expanded_volume o G a).le⟩

end DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Pool
