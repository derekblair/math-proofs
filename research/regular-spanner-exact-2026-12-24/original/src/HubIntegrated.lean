import HubDischarge
import HubEndpointTransportModular
open GraphClassRows
namespace HubIntegrated
theorem good_no {n d p m ρ : ℕ}
    (hg : HubEndpointCheck.good d p (m+ρ) ρ=true)
    (A : Fin n→Fin n→Bool) (isD : Fin n→Bool)
    (hl : ∀ x,A x x=false) (hs : ∀ x y,A x y=A y x)
    (he : (edgeSet A).card=d+p+ρ+m-2) (hm : d+p+ρ+m-2+2=n+m)
    (hD : ∑ x,indicator (isD x=true)=d)
    (hL : ∑ x,indicator (isD x=false)=p+ρ)
    (hDeg : ∀ x, if isD x then 2≤GraphClassRows.d A x ∧ GraphClassRows.d A x≤m+ρ else
      1≤GraphClassRows.d A x ∧ GraphClassRows.d A x≤p+ρ-1)
    (hNeed : ∀ x,isD x=true → d+p-1≤∑ v,indicator (A x v=true)*GraphClassRows.d A v) : False := by
  let Δ := max (m+ρ) (p+ρ-1)
  let T := d+p-1-Δ
  have h := HubEndpointCheck.good_spec hg
  change 4≤T ∧ 8≤Δ ∧
    4*((d+p-1:ℕ):ℝ)*d <
      (2*(d:ℝ)-2*(m+ρ:ℕ)-p+ρ+4)*((((d+p-1:ℕ):ℝ)-Δ)*Δ+(d+p-1:ℕ)) at h
  have ht : T+Δ=d+p-1 := by dsimp [T]; omega
  have hT : ((T:ℕ):ℝ)=((d+p-1:ℕ):ℝ)-Δ := by
    dsimp [T]
    rw [Nat.cast_sub (by dsimp [T] at h; omega : Δ≤d+p-1)]
  have hpos : ∀ x,1≤GraphClassRows.d A x := by
    intro x
    have hh := hDeg x
    cases hx : isD x <;> simp [hx] at hh <;> omega
  have hmax : ∀ x,GraphClassRows.d A x≤Δ := by
    intro x
    have hh := hDeg x
    cases hx : isD x <;> simp [hx] at hh
    · exact le_trans hh.2 (le_max_right _ _)
    · exact le_trans hh.2 (le_max_left _ _)
  have hmin : ∀ x,isD x=true → 2≤GraphClassRows.d A x := by
    intro x hx
    have hh := hDeg x
    simp [hx] at hh
    exact hh.1
  have hn : ∀ x,isD x=true → T+Δ≤∑ v,indicator (A x v=true)*GraphClassRows.d A v := by
    rw [ht]
    exact hNeed
  have he' : (edgeSet A).card+2=d+(p+ρ)+m := by
    rw [he]
    have ht0 : 4≤d+p-1 := by omega
    omega
  have hstrict : 4*((T:ℝ)+Δ)*d <
      (2*(d:ℝ)-2*(m+ρ:ℕ)-p+ρ+4)*((T:ℝ)*Δ+T+Δ) := by
    rw [hT]
    have hh : ((d+p-1:ℕ):ℝ)-Δ+Δ=((d+p-1:ℕ):ℝ) := by ring
    rw [hh]
    convert h.2.2 using 1; ring
  exact HubDischarge.hub_no_graph A isD h.1 h.2.1 hs hl hpos hmax hmin hn hD hL he'
    (le_refl _) (le_refl _) hstrict
#print axioms good_no
end HubIntegrated
