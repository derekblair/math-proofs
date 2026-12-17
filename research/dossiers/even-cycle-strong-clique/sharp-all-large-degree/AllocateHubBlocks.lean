import AlignedHubConnectors

namespace StrongCliqueWeighted
variable {V : Type*} [DecidableEq V]

theorem filter_triple_center_length (forced : V → Bool) (t : List (V × V × V)) :
    (t.filter (fun x ↦ forced x.2.1)).length =
      ((t.map (fun x ↦ x.2.1)).filter forced).length := by
  induction t with
  | nil => rfl
  | cons x t ih => cases hf : forced x.2.1 <;> simp [hf,ih]

/-- Choose endpoint and connector pairs for a prescribed list of hubs from
their contact pools, without touching an already committed clique reserve. -/
theorem allocate_hub_blocks (G : SimpleGraph V) (L H Z U : Finset V)
    (hLH : Disjoint L H) (hLZ : Disjoint L Z) (hHZ : Disjoint H Z) (hU : U ⊆ L)
    (hubs : List V) (hn : hubs.Nodup) (hH : ∀ h ∈ hubs, h ∈ H)
    (forced : V → Bool) (pool : V → Finset V) (conn : V → V → Finset V)
    (hp : ∀ h ∈ hubs, 2*hubs.length+U.card ≤ (pool h).card)
    (hL : ∀ h ∈ hubs, ∀ a ∈ pool h, a ∈ L)
    (hE : ∀ h ∈ hubs, forced h = false → ∀ a ∈ pool h, G.Adj a h)
    (hC : ∀ h ∈ hubs, forced h = true → ∀ a ∈ pool h,
      2*(hubs.filter forced).length ≤ (conn a h).card)
    (hConn : ∀ h a z, z ∈ conn a h → z ∈ Z ∧ G.Adj a z ∧ G.Adj z h) :
    ∃ P : List (List V), (∀ p ∈ P, AnchoredBlock G.Adj L p) ∧
      P.flatten.Nodup ∧ (P.flatten.toFinset ∩ L).card = 2*hubs.length ∧
      P.flatten.length = 3*hubs.length+2*(hubs.filter forced).length ∧
      (∀ v ∈ P.flatten, v ∈ L ∨ v ∈ H ∨ v ∈ Z) ∧
      (∀ v ∈ P.flatten, v ∉ U) := by
  obtain ⟨t,ht,hpool,htN,htU⟩ := fresh_pool_pairs pool hubs U hp
  let F := t.filter (fun x ↦ forced x.2.1)
  have hF : F.length = (hubs.filter forced).length := by
    change (t.filter (fun x ↦ forced x.2.1)).length = _
    rw [filter_triple_center_length,ht]
  have htm : ∀ x ∈ t, x.2.1 ∈ hubs := by
    intro x hx
    exact ht ▸ List.mem_map.mpr ⟨x,hx,rfl⟩
  obtain ⟨s,hs,hcp,hsN,_⟩ := fresh_split_pool_pairs
    (fun (x : V × V × V) ↦ conn x.1 x.2.1)
    (fun x ↦ conn x.2.2 x.2.1) F ∅ (by
      intro x hx
      obtain ⟨htx,hf⟩ := List.mem_filter.mp hx
      obtain ⟨ha,hb⟩ := hpool x htx
      simp only [hF,Finset.card_empty,Nat.add_zero]
      exact ⟨hC _ (htm x htx) hf _ ha,hC _ (htm x htx) hf _ hb⟩)
  obtain ⟨w,hw,hz,halign⟩ := align_hub_connectors (fun x ↦ forced x.2.1) t s hs
  have hwmem : ∀ x ∈ w, x.triple ∈ t := by
    intro x hx
    exact hw ▸ List.mem_map.mpr ⟨x,hx,rfl⟩
  have hwL : w.length = hubs.length := by
    have h1 : w.length = t.length := by simpa using congrArg List.length hw
    have h2 : t.length = hubs.length := by simpa using congrArg List.length ht
    exact h1.trans h2
  have hsL : s.length = (hubs.filter forced).length := by
    have he : s.length = F.length := by simpa using congrArg List.length hs
    exact he.trans hF
  have hA : ∀ x ∈ w, x.a ∈ L ∧ x.b ∈ L ∧ x.h ∈ H ∧
      (∀ v ∈ x.outside, v ∈ Z) ∧ x.word.IsChain G.Adj := by
    intro x hx
    have h0 := hwmem x hx
    have hh : x.h ∈ hubs := htm x.triple h0
    obtain ⟨ha,hb⟩ := hpool x.triple h0
    change x.a ∈ pool x.h at ha
    change x.b ∈ pool x.h at hb
    refine ⟨hL _ hh _ ha,hL _ hh _ hb,hH _ hh,?_⟩
    rcases halign x hx with ⟨hf,he⟩ | ⟨a,b,hm,he⟩
    · change forced x.h = false at hf
      exact ⟨by simp [HubBlock.outside,he],
        by simp [HubBlock.word,he,hE _ hh hf _ ha,(hE _ hh hf _ hb).symm]⟩
    · obtain ⟨ha',hb'⟩ := hcp (a,x.triple,b) hm
      obtain ⟨haz,hax,hah⟩ := hConn x.h x.a a ha'
      obtain ⟨hbz,hbx,hbh⟩ := hConn x.h x.b b hb'
      refine ⟨?_,by simp [HubBlock.word,he,hax,hah,hbh.symm,hbx.symm]⟩
      intro v hv
      simp only [HubBlock.outside,he,List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl | rfl
      · exact haz
      · exact hbz
  obtain ⟨hAnc,hN,hCard,hLen,hSupp⟩ := packed_hub_words G L H Z hLH hLZ hHZ w hA
    (by rwa [hubEndpoints_of_triples,hw])
    (by rwa [hubCenters_of_triples,hw,ht])
    (by rwa [hz])
  have hzL : (hubConnectors w).length = 2*(hubs.filter forced).length := by
    have hlen (u : List (V × (V × V × V) × V)) :
        (blockEndWord u).length = 2*u.length := by
      induction u with
      | nil => rfl
      | cons x t ih =>
        change (x.1::x.2.2::blockEndWord t).length = 2*(x::t).length
        simp only [List.length_cons,ih]
        omega
    rw [hz,hlen,hsL]
  rw [hwL] at hCard hLen
  rw [hzL] at hLen
  refine ⟨w.map HubBlock.word,hAnc,hN,hCard,hLen,hSupp,?_⟩
  intro v hv hvU
  obtain ⟨p,hp',hv'⟩ := List.mem_flatten.mp hv
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp'
  obtain ⟨_,_,hh,hz',_⟩ := hA x hx
  have hvL := hU hvU
  have hEnd : ∀ v ∈ [x.a,x.b], v ∉ U := by
    intro y hy
    apply htU y
    exact List.mem_flatMap.mpr ⟨x.triple,hwmem x hx,hy⟩
  have hHub : x.h ∉ L := fun h ↦ Finset.disjoint_left.mp hLH h hh
  cases ex : x.extra with
  | none =>
    simp only [HubBlock.word,ex,List.mem_cons,List.not_mem_nil,or_false] at hv'
    rcases hv' with rfl | rfl | rfl
    · exact hEnd _ (by simp) hvU
    · exact hHub hvL
    · exact hEnd _ (by simp) hvU
  | some y =>
    rcases y with ⟨a,b⟩
    have haZ := hz' a (by simp [HubBlock.outside,ex])
    have hbZ := hz' b (by simp [HubBlock.outside,ex])
    simp only [HubBlock.word,ex,List.mem_cons,List.not_mem_nil,or_false] at hv'
    rcases hv' with rfl | rfl | rfl | rfl | rfl
    · exact hEnd _ (by simp) hvU
    · exact Finset.disjoint_left.mp hLZ hvL haZ
    · exact hHub hvL
    · exact Finset.disjoint_left.mp hLZ hvL hbZ
    · exact hEnd _ (by simp) hvU

#print axioms allocate_hub_blocks
end StrongCliqueWeighted
