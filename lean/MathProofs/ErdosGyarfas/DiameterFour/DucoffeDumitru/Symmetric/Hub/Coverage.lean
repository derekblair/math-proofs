import MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru.Symmetric.Hub.Checker
import MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru.Symmetric.Coverage

/-!
# Transferring a single-hub graph to a larger fixed search

The hub receives label zero. Its neighbourhood is recorded in full, so
its saturation can be checked before applying the uniform cubic cap to
the other labels. Only isolated vertices are added in the transfer.
-/

namespace MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru.Symmetric.Hub

open SimpleGraph Completion Royle15

universe u

variable {n d : ℕ} {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

def Covered (n d : ℕ) : Prop :=
  ∀ t, 2 * t ≤ d → 1 + 3 * d - 2 * t ≤ n → Refuted n n (initial n d t)

theorem Covered.cycle (covered : Covered n d) {r : V} (hdiam : DiamLE G 4)
    (hd : G.degree r = d) (hbig : 3 < d) (hcub : ∀ v, v ≠ r → G.degree v = 3)
    (hle : Fintype.card V ≤ n) : HasDyadicCycle G := by
  classical
  subst d
  by_contra hno
  have hmin (v : V) : 3 ≤ G.degree v := by
    by_cases hv : v = r
    · rw [hv]; exact hbig.le
    · rw [hcub v hv]
  have no4 : ¬HasCycleOfLength G 4 := fun h => hno h.hasDyadicCycle_of_four
  obtain ⟨t,e,ht,hb,_,he,hEr,hE⟩ := Orders17.m17_exists_star_outside_equiv hmin no4 r
    (fun v hv => hcub v ((G.mem_neighborFinset _ _).mp hv).ne.symm)
  let H := G.comap e
  let iso : H ≃g G := comapIso G e
  let f := Fin.castLEEmb hle
  let K := H.map f
  have h0 : 0 < Fintype.card V := by have := G.degree_lt_card_verts r; omega
  have hk : K.degree (f ⟨0,h0⟩) = G.degree r := by
    unfold K
    rw [degree_map_apply, ← iso.degree_eq]
    exact congrArg (fun v => G.degree v) he
  have hK : Candidate n K := by
    refine ⟨?_, ?_, avoids_map f (fun h => hno ((hasDyadicCycle_iff_of_iso iso).mp h))⟩
    · intro a b hab
      obtain ⟨u,v,_,rfl,rfl⟩ := (map_adj f H a b).mp hab
      unfold K
      rw [degree_map_apply, ← iso.degree_eq]
      exact hmin _
    intro a
    unfold cap
    split
    · rename_i h
      by_cases ha : 0 < K.degree a
      · obtain ⟨b,hab⟩ := (K.degree_pos_iff_exists_adj a).mp ha
        obtain ⟨u,_,_,rfl,_⟩ := (map_adj f H a b).mp hab
        unfold K
        rw [degree_map_apply, ← iso.degree_eq]
        apply le_of_eq
        apply hcub
        intro hu
        have hu0 : u = ⟨0,h0⟩ := e.injective (hu.trans he.symm)
        subst u
        exact (Nat.lt_irrefl 0) h.1
      · omega
    · simpa using (K.degree_lt_card_verts a).le
  have hL : Local H := local_of_diam ⟨(Iso.comap e G).connected_iff.mpr hdiam.1,
    fun i j => (dist_comap_le e hdiam.1 i j).trans (hdiam.2 _ _)⟩
  apply covered t ht (hb.trans hle) K hK (hL.pad f)
  · refine seal_root (h0.trans_le hle) hk
      (fun p hp => ⟨(hEr p hp).1.trans_le hle, (hEr p hp).2.trans_le hle⟩) ?_
    intro p hp _ _
    have ha : H.Adj ⟨p.1,(hEr p hp).1⟩ ⟨p.2,(hEr p hp).2⟩ := hE p hp _ _
    exact (map_adj_apply (f := f)).mpr ha
  · intro i j h
    change pb n 0 i j = true at h
    rw [pb_zero] at h
    contradiction

end MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru.Symmetric.Hub
