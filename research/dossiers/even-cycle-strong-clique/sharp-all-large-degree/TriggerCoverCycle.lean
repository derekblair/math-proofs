import CoverCycleFromPools

namespace StrongCliqueWeighted
variable {V : Type*} [DecidableEq V]

/-- The missing-graph path bound and the local pool sizes force a cycle
of the specified deficit length when at least floor(l/3)+1 ports are rich. -/
theorem trigger_cover_cycle
    (G B : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel B.Adj]
    (I L H Z M R : Finset V)
    (cl : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → G.Adj a b)
    (hLI : L ⊆ I) (hHI : H ⊆ I)
    (hLH : Disjoint L H) (hLZ : Disjoint L Z) (hHZ : Disjoint H Z)
    (hLM : Disjoint L M) (hLR : Disjoint L R) (hMR : Disjoint M R)
    (hOff : Disjoint (M∪R) (H∪Z))
    (hCross : ∀ h ∈ H, ∀ a ∈ L, B.Adj h a ↔ ¬G.Adj a h)
    (l : ℕ) (hl : 2 ≤ l)
    (hb : 2*(2*H.card+2*(l/3+1))+l/2 ≤ L.card)
    (hFree : 2*H.card+2*(l/3+1)+4 ≤ L.card)
    (hPath : ∀ t, PathDensity.InSetPath B.Adj I t → t.length ≤ l+1)
    (mate : V → V)
    (hm : ∀ a ∈ L, mate a ∈ M)
    (hi : ∀ a ∈ L, ∀ b ∈ L, mate a = mate b → a = b)
    (he : ∀ a ∈ L, G.Adj a (mate a))
    (ports : Finset V) (hpR : ports ⊆ R) (hpN : l/3+1 ≤ ports.card)
    (rp : V → Finset V)
    (hRp : ∀ p ∈ ports, ∀ a ∈ rp p, a ∈ L ∧ G.Adj (mate a) p)
    (hRpN : ∀ p ∈ ports, 2*(l/3+1) ≤ (rp p).card)
    (conn : V → V → Finset V)
    (hConn : ∀ h a z, z ∈ conn a h → z ∈ Z ∧ G.Adj a z ∧ G.Adj z h)
    (hConnN : ∀ h ∈ H, ∀ a ∈ L, B.Adj h a → l ≤ (conn a h).card) :
    ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧
      c.length = L.card+H.card+l+1 := by
  classical
  let T := 2*H.card+2*(l/3+1)
  let good := fun h : V ↦ L.filter (fun a ↦ G.Adj a h)
  let bad := fun h : V ↦ L.filter (B.Adj h)
  let forced := fun h : V ↦ decide ((good h).card<T)
  let F := H.filter (fun h ↦ (good h).card<T)
  have hF : F ⊆ H := Finset.filter_subset _ _
  have hFbad : ∀ h ∈ F, (L.filter (fun a ↦ ¬B.Adj h a)).card ≤ T-1 := by
    intro h hh
    obtain ⟨hhH,hn⟩ := Finset.mem_filter.mp hh
    have heq : L.filter (fun a ↦ ¬B.Adj h a) = good h := by
      ext a
      simp only [Finset.mem_filter,good]
      constructor
      · rintro ⟨ha,hP⟩
        exact ⟨ha,Classical.byContradiction (fun hn ↦ hP ((hCross h hhH a ha).mpr hn))⟩
      · rintro ⟨ha,hP⟩
        exact ⟨ha,fun hn ↦ ((hCross h hhH a ha).mp hn) hP⟩
    rw [heq]
    omega
  have hcF : F.card ≤ l/2 :=
    forced_hubs_card_le B I L F hLI (hF.trans hHI)
      (fun a ha hL' ↦ Finset.disjoint_left.mp hLH hL' (hF ha)) (l/2) (T-1)
      (by change 2*T+l/2 ≤ L.card at hb; omega) hFbad
      (fun t ht ↦ (hPath t ht).trans (by omega))
  let hubs := H.toList
  have hHF : (hubs.filter forced).toFinset = F := by
    ext a
    simp only [hubs,forced,F,List.mem_toFinset,List.mem_filter,Finset.mem_toList,
      Finset.mem_filter,decide_eq_true_eq]
  have hForceLen : (hubs.filter forced).length = F.card := by
    rw [← hHF,List.toFinset_card_of_nodup ((Finset.nodup_toList H).filter _)]
  obtain ⟨m,j,hm1,hm2,hj,heq⟩ := linear_gain_replacement_arithmetic l F.card hl (by omega)
  obtain ⟨P,hP,hPc⟩ := Finset.exists_subset_card_eq (hm2.trans hpN)
  have hPL : P.toList.length = m := (Finset.length_toList _).trans hPc
  have hHL : hubs.length = H.card := Finset.length_toList _
  let pool := fun h ↦ if forced h then bad h else good h
  have hPool : ∀ h ∈ hubs, 2*hubs.length+2*P.toList.length ≤ (pool h).card := by
    intro h hh
    have hhH := Finset.mem_toList.mp hh
    rw [hHL,hPL]
    have hT : 2*H.card+2*m ≤ T := by dsimp [T]; omega
    apply hT.trans
    cases he' : forced h with
    | false =>
      have hnf : ¬(good h).card<T := by simpa [forced] using he'
      simpa [pool,he'] using (Nat.le_of_not_gt hnf)
    | true =>
      have hF' : h ∈ F := Finset.mem_filter.mpr ⟨hhH,by simpa [forced] using he'⟩
      have hp0 := hFbad h hF'
      have hUnion : bad h ∪ (L.filter (fun a ↦ ¬B.Adj h a)) = L := by
        ext a
        simp only [bad,Finset.mem_union,Finset.mem_filter]
        tauto
      have hSum : L.card ≤ (bad h).card+(T-1) := by
        rw [← hUnion]
        exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left hp0 _)
      have hTB : T ≤ (bad h).card := by change 2*T+l/2 ≤ L.card at hb; omega
      simpa [pool,he'] using hTB
  have hPoolL : ∀ h ∈ hubs, ∀ a ∈ pool h, a ∈ L := by
    intro h hh a ha
    cases hh' : forced h
    · exact (Finset.mem_filter.mp (by simpa [pool,hh',good] using ha :
        a ∈ L.filter (fun z ↦ G.Adj z h))).1
    · exact (Finset.mem_filter.mp (by simpa [pool,hh',bad] using ha :
        a ∈ L.filter (B.Adj h))).1
  obtain ⟨u,c,hCy,hLen⟩ := cover_cycle_from_pools G L H Z M R cl
    hLH hLZ hHZ hLM hLR hMR hOff mate hm hi he P.toList (Finset.nodup_toList _)
    (fun a ha ↦ hpR (hP (Finset.mem_toList.mp ha))) rp
    (fun a ha ↦ hRp a (hP (Finset.mem_toList.mp ha)))
    (by
      intro a ha
      rw [hPL]
      exact (Nat.mul_le_mul_left 2 hm2).trans (hRpN a (hP (Finset.mem_toList.mp ha))))
    hubs (Finset.nodup_toList _) (fun a ha ↦ Finset.mem_toList.mp ha)
    forced pool conn hPool hPoolL
    (by
      intro h hh hf a ha
      exact (Finset.mem_filter.mp (by simpa [pool,hf,good] using ha :
        a ∈ L.filter (fun z ↦ G.Adj z h))).2)
    (by
      intro h hh hf a ha
      have hba := (Finset.mem_filter.mp (by simpa [pool,hf,bad] using ha :
        a ∈ L.filter (B.Adj h))).2
      rw [hForceLen]
      exact (show 2*F.card ≤ l by omega).trans
        (hConnN h (Finset.mem_toList.mp hh) a (hPoolL h hh a ha) hba))
    hConn j (by rw [hPL,hHL]; omega) (Or.inl (by rw [hPL]; omega))
  refine ⟨u,c,hCy,?_⟩
  rw [hPL,hHL,hForceLen] at hLen
  omega

#print axioms trigger_cover_cycle
end StrongCliqueWeighted
