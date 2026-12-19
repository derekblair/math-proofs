import ForcedHubAlternation

namespace StrongCliqueWeighted
variable {V : Type*} [DecidableEq V]

def richPortWord (mate : V → V) (w : V × V × V) : List V :=
  [w.1,mate w.1,w.2.1,mate w.2.2,w.2.2]

theorem mem_richPortWord (mate : V → V) (w : V × V × V) (x : V) :
    x ∈ richPortWord mate w ↔
      x ∈ [w.1,w.2.2] ∨ (∃ a ∈ [w.1,w.2.2], x = mate a) ∨ x = w.2.1 := by
  simp [richPortWord]
  tauto

theorem rich_port_block_pack (G : SimpleGraph V) (L M R : Finset V)
    (mate : V → V)
    (hLM : Disjoint L M) (hLR : Disjoint L R) (hMR : Disjoint M R)
    (hm : ∀ a ∈ L, mate a ∈ M)
    (hi : ∀ a ∈ L, ∀ b ∈ L, mate a = mate b → a = b)
    (he : ∀ a ∈ L, G.Adj a (mate a))
    (w : List (V × V × V))
    (hc : (w.map (fun x ↦ x.2.1)).Nodup)
    (hn : (blockEndWord w).Nodup)
    (hw : ∀ x ∈ w, x.1 ∈ L ∧ x.2.2 ∈ L ∧ x.2.1 ∈ R ∧
      G.Adj (mate x.1) x.2.1 ∧ G.Adj (mate x.2.2) x.2.1) :
    (∀ p ∈ w.map (richPortWord mate), AnchoredBlock G.Adj L p) ∧
      (w.map (richPortWord mate)).flatten.Nodup ∧
      (w.map (richPortWord mate)).flatten.length = 5*w.length := by
  induction w with
  | nil => simp
  | cons x t ih =>
    rcases x with ⟨a,r,b⟩
    obtain ⟨ha,hb,hr,har,hbr⟩ := hw (a,r,b) (by simp)
    have hw' : ∀ x ∈ t, x.1 ∈ L ∧ x.2.2 ∈ L ∧ x.2.1 ∈ R ∧
        G.Adj (mate x.1) x.2.1 ∧ G.Adj (mate x.2.2) x.2.1 :=
      fun x hx ↦ hw x (List.mem_cons_of_mem _ hx)
    change (r::t.map (fun x ↦ x.2.1)).Nodup at hc
    change (a::b::blockEndWord t).Nodup at hn
    obtain ⟨hra,hct⟩ := List.nodup_cons.mp hc
    obtain ⟨haa,hn'⟩ := List.nodup_cons.mp hn
    obtain ⟨hba,hnt⟩ := List.nodup_cons.mp hn'
    obtain ⟨ht,htn,htl⟩ := ih hct hnt hw'
    have hab : a ≠ b := fun e ↦ haa (by simp [e])
    have hma := hm a ha
    have hmb := hm b hb
    have hLtM : ∀ {y z : V}, y ∈ L → z ∈ M → y ≠ z := by
      intro y z hy hz e
      exact Finset.disjoint_left.mp hLM hy (e ▸ hz)
    have hLtR : ∀ {y z : V}, y ∈ L → z ∈ R → y ≠ z := by
      intro y z hy hz e
      exact Finset.disjoint_left.mp hLR hy (e ▸ hz)
    have hMtR : ∀ {y z : V}, y ∈ M → z ∈ R → y ≠ z := by
      intro y z hy hz e
      exact Finset.disjoint_left.mp hMR hy (e ▸ hz)
    have habm : mate a ≠ mate b := fun e ↦ hab (hi a ha b hb e)
    have hblock : AnchoredBlock G.Adj L (richPortWord mate (a,r,b)) := by
      simp [AnchoredBlock,richPortWord,he a ha,har,hbr.symm,(he b hb).symm,ha,hb]
    have hblockN : (richPortWord mate (a,r,b)).Nodup := by
      simp [richPortWord,hab,habm,hLtM ha hma,hLtM ha hmb,hLtM hb hma,
        hLtM hb hmb,hLtR ha hr,hLtR hb hr,hMtR hma hr,hMtR hmb hr,
        Ne.symm (hLtM hb hma),Ne.symm (hLtM hb hmb),Ne.symm (hLtR hb hr),
        Ne.symm (hMtR hmb hr)]
    refine ⟨?_,?_,?_⟩
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact hblock
      · exact ht _ hp
    · change (richPortWord mate (a,r,b) ++ (t.map (richPortWord mate)).flatten).Nodup
      refine List.nodup_append.mpr ⟨hblockN,htn,?_⟩
      intro y hy z hz hEq
      subst z
      obtain ⟨p,hp,hyp⟩ := List.mem_flatten.mp hz
      obtain ⟨w,hwT,rfl⟩ := List.mem_map.mp hp
      obtain ⟨hwA,hwB,hwR,_,_⟩ := hw' w hwT
      have hEnds : ∀ v ∈ [a,b], v ∈ L ∧ v ∉ blockEndWord t := by
        intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact ⟨ha,fun h ↦ haa (List.mem_cons_of_mem _ h)⟩
        · have e : v = b := by simpa using hv
          subst v
          exact ⟨hb,hba⟩
      have hOther : ∀ v ∈ [w.1,w.2.2], v ∈ L ∧ v ∈ blockEndWord t := by
        intro v hv
        refine ⟨?_,List.mem_flatMap.mpr ⟨w,hwT,hv⟩⟩
        rcases List.mem_cons.mp hv with rfl | hv
        · exact hwA
        · have e : v = w.2.2 := by simpa using hv
          exact e.symm ▸ hwB
      rcases (mem_richPortWord mate (a,r,b) y).mp hy with h | ⟨u,hu,heq⟩ | heq
      · obtain ⟨hyL,hyN⟩ := hEnds y h
        rcases (mem_richPortWord mate w y).mp hyp with h' | ⟨v,hv,e⟩ | e
        · exact hyN (hOther y h').2
        · exact hLtM hyL (hm v (hOther v hv).1) e
        · exact hLtR hyL hwR e
      · obtain ⟨huL,huN⟩ := hEnds u hu
        rcases (mem_richPortWord mate w y).mp hyp with h' | ⟨v,hv,e⟩ | e
        · exact hLtM (hOther y h').1 (hm u huL) heq
        · have ee := hi u huL v (hOther v hv).1 (heq.symm.trans e)
          exact huN (ee.symm ▸ (hOther v hv).2)
        · exact hMtR (hm u huL) hwR (heq.symm.trans e)
      · rcases (mem_richPortWord mate w y).mp hyp with h' | ⟨v,hv,e⟩ | e
        · exact hLtR (hOther y h').1 hr heq
        · exact hMtR (hm v (hOther v hv).1) hr (e.symm.trans heq)
        · have hh : w.2.1 ∈ t.map (fun x ↦ x.2.1) := List.mem_map.mpr ⟨w,hwT,rfl⟩
          have hrr : r = w.2.1 := heq.symm.trans e
          exact hra (hrr.symm ▸ hh)
    · change (richPortWord mate (a,r,b) ++ (t.map (richPortWord mate)).flatten).length = 5*( ((a,r,b)::t).length)
      rw [List.length_append,htl,List.length_cons,Nat.mul_succ]
      have hl : (richPortWord mate (a,r,b)).length = 5 := rfl
      omega

/-- Allocate endpoint pairs and expand all selected rich ports simultaneously.
The reserve may contain, for example, the closing anchors and endpoints of
the other blocks. The already-created mate and port classes must avoid it. -/
theorem allocate_rich_port_blocks (G : SimpleGraph V) (L M R U : Finset V)
    (mate : V → V)
    (hLM : Disjoint L M) (hLR : Disjoint L R) (hMR : Disjoint M R)
    (hMU : Disjoint M U) (hRU : Disjoint R U)
    (hm : ∀ a ∈ L, mate a ∈ M)
    (hi : ∀ a ∈ L, ∀ b ∈ L, mate a = mate b → a = b)
    (he : ∀ a ∈ L, G.Adj a (mate a))
    (ports : List V) (hpn : ports.Nodup) (hpR : ∀ p ∈ ports, p ∈ R)
    (pool : V → Finset V)
    (hpool : ∀ p ∈ ports, ∀ a ∈ pool p, a ∈ L ∧ G.Adj (mate a) p)
    (hs : ∀ p ∈ ports, 2*ports.length+U.card ≤ (pool p).card) :
    ∃ P : List (List V), (∀ p ∈ P, AnchoredBlock G.Adj L p) ∧
      P.flatten.Nodup ∧ P.flatten.length = 5*ports.length ∧
      (∀ v ∈ P.flatten, v ∉ U) := by
  obtain ⟨w,hw,hcontact,hn,hu⟩ := fresh_pool_pairs pool ports U hs
  have hh : ∀ x ∈ w, x.1 ∈ L ∧ x.2.2 ∈ L ∧ x.2.1 ∈ R ∧
      G.Adj (mate x.1) x.2.1 ∧ G.Adj (mate x.2.2) x.2.1 := by
    intro x hx
    have hp : x.2.1 ∈ ports := hw ▸ List.mem_map.mpr ⟨x,hx,rfl⟩
    obtain ⟨ha,hb⟩ := hcontact x hx
    obtain ⟨haL,haG⟩ := hpool _ hp _ ha
    obtain ⟨hbL,hbG⟩ := hpool _ hp _ hb
    exact ⟨haL,hbL,hpR _ hp,haG,hbG⟩
  obtain ⟨hA,hN,hL⟩ := rich_port_block_pack G L M R mate hLM hLR hMR hm hi he w
    (hw.symm ▸ hpn) hn hh
  have hwL : w.length = ports.length := by simpa using congrArg List.length hw
  refine ⟨w.map (richPortWord mate),hA,hN,hL.trans (congrArg (5*·) hwL),?_⟩
  intro v hv hvU
  obtain ⟨p,hp,hvp⟩ := List.mem_flatten.mp hv
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
  obtain ⟨ha,hb,hr,_,_⟩ := hh x hx
  rcases (mem_richPortWord mate x v).mp hvp with hv | ⟨a,ha',rfl⟩ | rfl
  · exact hu _ (List.mem_flatMap.mpr ⟨x,hx,hv⟩) hvU
  · have haL : a ∈ L := by
      rcases List.mem_cons.mp ha' with rfl | hb'
      · exact ha
      · have e : a = x.2.2 := by simpa using hb'
        exact e.symm ▸ hb
    exact Finset.disjoint_left.mp hMU (hm a haL) hvU
  · exact Finset.disjoint_left.mp hRU hr hvU

#print axioms allocate_rich_port_blocks
#print axioms rich_port_block_pack
end StrongCliqueWeighted
