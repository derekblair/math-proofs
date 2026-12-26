import MathProofs.DyadicRank.MomentLeaves

/-! Share the auxiliary search and coefficient setup across all
survivor lists. Keep the original narrower input and sieve words. -/
noncomputable section
namespace DyadicRank.MomentGrid
open Hier
open Sieve (Weight small path_count overheadCost)
open WordSieve (signedRow mapCharged rowColumns signedRow_spec signedPaths_spec Row unpack reprRow
  unpack_repr leafSum leafSum_le evalRows sieveTransfers target evalRows_spec sieveTransfers_le)
variable {n q r p : ℕ} [Fact q.Prime] {o : Order (Fin n)} {N : Route.Input n}

def pathsAt (b M α : ℕ) (o : Order (Fin n)) (t : Store (Fin n) (ZMod q) (depth o))
    (diag : Bool) (ks : List (Weights (Fin n))) (u v : Weight (Fin n)) :=
  let B := bits n b
  let x := signedRow b q M u
  let y := signedRow b q M v
  let l := mapCharged (mapCharged (signedRow b q M)) ks
  let a := leaf B α o t diag l.1 x.1 y.1
  (a.1,setup n B + (x.2+y.2+l.2+a.2))

def pathsBound (n d b M α r m j : ℕ) :=
  let B := bits n b
  setup n B + ((2+m)*rowColumns n b M + leafBound n d B α r m m j)

theorem pathsAt_spec (b M α : ℕ) (hb : q ≤ 2^b) (t : Store (Fin n) (ZMod q) (depth o))
    (ht : Fits r (depth o) t) (hr : 1 ≤ r)
    (he : Holds (Sparse.edge (ZMod q) N) (depth o) o.vertices t)
    (diag : Bool) (ks : List (Weights (Fin n))) (u v : Weight (Fin n))
    (hu : small M u) (hv : small M v) (hk : ∀ ws ∈ ks, ∀ f ∈ ws, small M f) :
    let y := pathsAt b M α o t diag ks u v
    y.1 = (masked diag N ks u v : ZMod q).val ∧
    y.2 ≤ pathsBound n (depth o) b M α r (internal ks) ks.length := by
  obtain ⟨hq,hl,_⟩ := bits_spec n hb
  obtain ⟨ha,hc⟩ := leaf_spec (o := o) _ α hq hl t ht hr he diag ks u v (internal ks) (len_le ks)
  simp only [pathsAt,signedRow_spec b M hb u hu,signedRow_spec b M hb v hv,
    signedPaths_spec b M hb ks hk,pathsBound]
  refine ⟨ha,Nat.add_le_add_left (Nat.add_le_add (le_of_eq ?_) hc) _⟩
  ring

def terminal (B α : ℕ) (o : Order (Fin n)) (t : Store (Fin n) (ZMod q) (depth o))
    (x y : Row (Fin n)) (zs : List (Row (Fin n))) :=
  leaf B α o t false (zs.map fun z => [unpack q z]) (unpack q x) (unpack q y)

theorem terminal_spec (B α : ℕ) (hq : q ≤ 2^B) (hl : searchLimit (n+18) ≤ 2^B)
    (t : Store (Fin n) (ZMod q) (depth o)) (ht : Fits r (depth o) t) (hr : 1 ≤ r)
    (he : Holds (Sparse.edge (ZMod q) N) (depth o) o.vertices t)
    (u v : Weight (Fin n)) (zs : List (Weight (Fin n))) :
    let y := terminal B α o t (reprRow q u) (reprRow q v) (zs.map (reprRow q))
    y.1 = (masked false N (Sieve.paths zs) u v : ZMod q).val ∧
    y.2 ≤ leafBound n (depth o) B α r 1 zs.length zs.length := by
  have hk : ∀ ws ∈ Sieve.paths zs, ws.length ≤ 1 := by
    intro ws hw
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hw
    exact le_rfl
  have h := leaf_spec (o := o) B α hq hl t ht hr he false (Sieve.paths zs) u v 1 hk
  rw [path_count] at h
  simpa only [terminal,List.map_map,Function.comp_def,Sieve.paths,liftPath,
    List.map_cons,List.map_nil,unpack_repr,List.length_map] using h

def branches (n d B α r p : ℕ) := leafSum p (fun j => leafBound n d B α r 1 j j)

theorem branches_le (n d B α r p : ℕ) (hr : 1 ≤ r) :
    branches n d B α r p ≤ p.factorial * leafBound n d B α r 1 p p := by
  unfold branches
  apply leafSum_le
  intro j hj
  have hR : 1 ≤ width d r 1 := hr.trans (Nat.le_add_right _ _)
  have he := Sieve.rate_mono d (width d r 1) w (by norm_num [w]) hR hj
  dsimp only [leafBound]
  refine Nat.add_le_add ?_ (Nat.mul_le_mul_left _ (selectFee_mono n le_rfl hj))
  apply Nat.mul_le_mul_right
  apply Nat.add_le_add
  · gcongr
  · exact Nat.ceil_le.mpr ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)) (rate_nonneg B)).trans (Nat.le_ceil _))

def injectAt (b M α : ℕ) (o : Order (Fin n)) (t : Store (Fin n) (ZMod q) (depth o))
    (u v : Weight (Fin n)) (ws : Fin p → Weight (Fin n)) :=
  let B := bits n b
  let a := evalRows b q M (terminal B α o t) u v ws
  (a.1,setup n B + a.2 + sieveTransfers n p * (b+α+1))

def injectBound (n d b M α r p : ℕ) :=
  let B := bits n b
  setup n B + (WordSieve.columns b n M p + branches n d B α r p) +
    3*overheadCost n p * (b+α+1)

theorem injectAt_spec (b M α : ℕ) (hb : q ≤ 2^b) (t : Store (Fin n) (ZMod q) (depth o))
    (ht : Fits r (depth o) t) (hr : 1 ≤ r)
    (he : Holds (Sparse.edge (ZMod q) N) (depth o) o.vertices t)
    (u v : Weight (Fin n)) (ws : Fin p → Weight (Fin n))
    (hu : small M u) (hv : small M v) (hw : ∀ i, small M (ws i)) :
    let y := injectAt b M α o t u v ws
    y.1 = (target N u v ws : ZMod q).val ∧
    y.2 ≤ injectBound n (depth o) b M α r p := by
  obtain ⟨hq,hl,_⟩ := bits_spec n hb
  obtain ⟨ha,hc⟩ := evalRows_spec b M hb (terminal (bits n b) α o t) u v ws hu hv hw
    (fun j => leafBound n (depth o) (bits n b) α r 1 j j)
    (terminal_spec (o := o) _ α hq hl t ht hr he u v)
  exact ⟨ha,Nat.add_le_add (Nat.add_le_add_left hc _) (Nat.mul_le_mul_right _ (sieveTransfers_le n p))⟩

end DyadicRank.MomentGrid
