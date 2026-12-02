
import StarOuter
import HeptagonTree

namespace TriangleLift
variable {V ι : Type*} {G : SimpleGraph V}

def endpointCharge (M : V → Bool) (v w : V) : ℕ :=
  (if M v then 1 else 0) + (if M w then 1 else 0)

theorem sole_mark_other {M : V → Bool} {L : List V} {o v : V}
    (h : L.countP M=1) (ho : o∈L) (hv : v∈L)
    (hmo : M o=true) (hne : v≠o) : M v=false := by
  classical
  cases he : M v
  · rfl
  · let S := (L.filter M).toFinset
    have vS : v ∈ S := List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hv,he⟩)
    have oS : o ∈ S := List.mem_toFinset.mpr (List.mem_filter.mpr ⟨ho,hmo⟩)
    have t : 1<S.card := Finset.one_lt_card.mpr ⟨v,vS,o,oS,hne⟩
    have cap : S.card ≤ L.countP M := by
      rw [List.countP_eq_length_filter]
      exact List.toFinset_card_le _
    omega

structure QuadrangleHolders (F : CubicFaceSystem G ι) (M : V → Bool)
    (o : V) (q f g : ι) (s : V) (B : List V) : Prop where
  qf : q ≠ f
  qg : q ≠ g
  fg : f ≠ g
  faceF : faceUses (F.word f) o s
  faceG : faceUses (F.word g) o s
  qFaceF : ∃ r, faceUses (F.word q) o r ∧ faceUses (F.word f) o r ∧ M r=false
  qFaceG : ∃ r, faceUses (F.word q) o r ∧ faceUses (F.word g) o r ∧ M r=false
  exactMeet : meetExactly (F.word f) (F.word g) o s
  holderF : 1 ≤ (F.word f).countP M
  holderG : 1 ≤ (F.word g).countP M
  charge : 1 ≤ endpointCharge M o s ∧ endpointCharge M o s ≤ 2
  cycle : CycleWord G.Adj B
  length : B.length+2 = (F.word f).length+(F.word g).length
  marks : B.countP M+1+endpointCharge M o s = (F.word f).countP M+(F.word g).countP M

/-- The other two holders of the sole marked Q1 vertex have a genuine
outside cycle, with charge equal to the marked endpoints of their mutual edge. -/
theorem q1_holder_boundary (F : CubicFaceSystem G ι) (M : V → Bool)
    {q : ι} {o : V} (hQ : (F.word q).length=4) (hM : (F.word q).countP M=1)
    (ho : o∈F.word q) (hmo : M o=true) :
    ∃ f g s B, QuadrangleHolders F M o q f g s B := by
  obtain ⟨i,j,k,S,hij,hik,hjk,hi,hj,hk,hAll⟩ := F.local_star o
  obtain ⟨B,hB,hL,hMark⟩ := polyhedral_star_outer G M S
  have haO : S.a ≠ o := fun e => G.loopless.irrefl o ((S.cubic o).mpr (Or.inl e.symm))
  have hbO : S.b ≠ o := fun e => G.loopless.irrefl o ((S.cubic o).mpr (Or.inr (Or.inl e.symm)))
  have hcO : S.c ≠ o := fun e => G.loopless.irrefl o ((S.cubic o).mpr (Or.inr (Or.inr e.symm)))
  have si : Sector (F.word i) o S.a S.b := hi ▸ S.sector₁₂
  have sj : Sector (F.word j) o S.b S.c := hj ▸ S.sector₂₃
  have sk : Sector (F.word k) o S.a S.c := hk ▸ S.sector₁₃
  have holder (p : ι) (hp : o∈F.word p) : 1 ≤ (F.word p).countP M := by
    by_contra hh
    have hm : (F.word p).countP M=0 := by omega
    have hzero := unmarked_face_member hm hp
    simp [hmo] at hzero
  have hCi := sector_vertices G (F.cycle i) si
  have hCj := sector_vertices G (F.cycle j) sj
  have hCk := sector_vertices G (F.cycle k) sk
  have bounds (s : V) : 1 ≤ endpointCharge M o s ∧ endpointCharge M o s ≤ 2 := by
    cases hs : M s <;> simp [endpointCharge,hmo,hs]
  rw [hi,hj,hk] at hL hMark
  rcases (hAll q).mp ho with eq|eq|eq
  · subst q
    have hm₁ := sole_mark_other hM ho hCi.2.1 hmo haO
    have hm₂ := sole_mark_other hM ho hCi.2.2 hmo hbO
    have eF : faceUses (F.word j) o S.c := ⟨S.b,sj.swap⟩
    have eG : faceUses (F.word k) o S.c := ⟨S.a,sk.swap⟩
    refine ⟨j,k,S.c,B,⟨hij,hik,hjk,eF,eG,⟨S.b,⟨S.a,si.swap⟩,⟨S.c,sj⟩,hm₂⟩,⟨S.a,⟨S.b,si⟩,⟨S.c,sk⟩,hm₁⟩,F.shared_edge_intersection hjk eF eG,
      holder j hCj.1,holder k hCk.1,bounds _,hB,by omega,?_⟩⟩
    simp [endpointCharge,hmo,hm₁,hm₂] at hMark ⊢
    omega
  · subst q
    have hm₁ := sole_mark_other hM ho hCj.2.1 hmo hbO
    have hm₂ := sole_mark_other hM ho hCj.2.2 hmo hcO
    have eF : faceUses (F.word i) o S.a := ⟨S.b,si⟩
    have eG : faceUses (F.word k) o S.a := ⟨S.c,sk⟩
    refine ⟨i,k,S.a,B,⟨hij.symm,hjk,hik,eF,eG,⟨S.b,⟨S.c,sj⟩,⟨S.a,si.swap⟩,hm₁⟩,⟨S.c,⟨S.b,sj.swap⟩,⟨S.a,sk.swap⟩,hm₂⟩,F.shared_edge_intersection hik eF eG,
      holder i hCi.1,holder k hCk.1,bounds _,hB,by omega,?_⟩⟩
    simp [endpointCharge,hmo,hm₁,hm₂] at hMark ⊢
    omega
  · subst q
    have hm₁ := sole_mark_other hM ho hCk.2.1 hmo haO
    have hm₂ := sole_mark_other hM ho hCk.2.2 hmo hcO
    have eF : faceUses (F.word i) o S.b := ⟨S.a,si.swap⟩
    have eG : faceUses (F.word j) o S.b := ⟨S.c,sj⟩
    refine ⟨i,j,S.b,B,⟨hik.symm,hjk.symm,hij,eF,eG,⟨S.a,⟨S.c,sk⟩,⟨S.b,si⟩,hm₁⟩,⟨S.c,⟨S.a,sk.swap⟩,⟨S.b,sj.swap⟩,hm₂⟩,F.shared_edge_intersection hij eF eG,
      holder i hCi.1,holder j hCj.1,bounds _,hB,by omega,?_⟩⟩
    simp [endpointCharge,hmo,hm₁,hm₂] at hMark ⊢
    omega

#print axioms q1_holder_boundary
end TriangleLift

namespace TriangleLift
variable {V ι : Type*} {G : SimpleGraph V}

/-- Any length in the exact perimeter/mark interval of the Q1 holder star is
realized by a genuine simple cycle of the truncated graph. -/
theorem QuadrangleHolders.lift {F : CubicFaceSystem G ι} {M : V → Bool}
    {o s : V} {q f g : ι} {B : List V} (h : QuadrangleHolders F M o q f g s B)
    (port : V → V → Fin 3)
    (hmarked : ∀ v, M v = true → ∀ {x y}, G.Adj v x → G.Adj v y →
      port v x = port v y → x = y)
    (hunmarked : ∀ v, M v = false → ∀ {w}, G.Adj v w → port v w = 0) :
    let d := (F.word f).length+(F.word g).length-2
    let m := (F.word f).countP M+(F.word g).countP M-1-endpointCharge M o s
    ∀ k ≤ m, ∃ U : List (V × Fin 3),
      CycleWord (truncatedGraph G M port).Adj U ∧ U.length=d+m+k := by
  dsimp only
  intro k hk
  have hD := h.length
  have hM := h.marks
  obtain ⟨U,hU,hLen⟩ := word_lift G M port hmarked hunmarked h.cycle k (by omega)
  exact ⟨U,hU,by omega⟩

theorem q1_holder_lifts (F : CubicFaceSystem G ι) (M : V → Bool)
    {q : ι} {o : V} (hQ : (F.word q).length=4) (hM : (F.word q).countP M=1)
    (ho : o∈F.word q) (hmo : M o=true)
    (port : V → V → Fin 3)
    (hmarked : ∀ v, M v = true → ∀ {x y}, G.Adj v x → G.Adj v y →
      port v x = port v y → x = y)
    (hunmarked : ∀ v, M v = false → ∀ {w}, G.Adj v w → port v w = 0) :
    ∃ f g s B, QuadrangleHolders F M o q f g s B ∧
      (let d := (F.word f).length+(F.word g).length-2
       let m := (F.word f).countP M+(F.word g).countP M-1-endpointCharge M o s
       ∀ k ≤ m, ∃ U : List (V × Fin 3),
         CycleWord (truncatedGraph G M port).Adj U ∧ U.length=d+m+k) := by
  obtain ⟨f,g,s,B,h⟩ := q1_holder_boundary F M hQ hM ho hmo
  exact ⟨f,g,s,B,h,h.lift port hmarked hunmarked⟩

#print axioms QuadrangleHolders.lift
#print axioms q1_holder_lifts
end TriangleLift

namespace TriangleLift

def avoidsTargets (d m : ℕ) : Prop :=
  ∀ t : ℕ, t=4 ∨ t=8 ∨ t=16 ∨ t=32 → ¬ (d+m ≤ t ∧ t ≤ d+2*m)

theorem avoidsTargets_four {d m : ℕ} (h : avoidsTargets d m) :
    (4<d+m ∨ d+2*m<4) ∧ (8<d+m ∨ d+2*m<8) ∧
      (16<d+m ∨ d+2*m<16) ∧ (32<d+m ∨ d+2*m<32) := by
  have a := h 4 (by simp)
  have b := h 8 (by simp)
  have c := h 16 (by simp)
  have e := h 32 (by simp)
  omega

theorem q1_ordinary_palette (d m : ℕ)
    (dlo : 4≤d) (dhi : d≤9) (mlo : 1≤m) (mhi : m≤d)
    (hp : avoidsTargets d m) (hq : avoidsTargets (d+2) m)
    (hExclude : d=9 → m≠2 ∧ m≠8 ∧ m≠9) :
    (d=5 ∧ m=4) ∨ (d=6 ∧ m=3) ∨
    (d=7 ∧ (m=2 ∨ m=3)) ∨ (d=8 ∧ (m=1 ∨ m=2)) ∨ (d=9 ∧ m=1) := by
  have hp' := avoidsTargets_four hp
  have hq' := avoidsTargets_four hq
  interval_cases d <;> omega

/-- The six unordered ordinary holder pairs are exactly represented here by
their five possible outer (perimeter, marks) values. Each value lifts 16. -/
theorem q1_ordinary_star_forces16 {d e m n t : ℕ}
    (dlo : 4≤d) (dhi : d≤9) (elo : 4≤e) (ehi : e≤9)
    (mlo : 1≤m) (mhi : m≤d) (nlo : 1≤n) (nhi : n≤e)
    (hf : avoidsTargets d m) (hg : avoidsTargets e n)
    (hqf : avoidsTargets (d+2) m) (hqg : avoidsTargets (e+2) n)
    (exf : d=9 → m≠2 ∧ m≠8 ∧ m≠9) (exg : e=9 → n≠2 ∧ n≠8 ∧ n≠9)
    (tlo : 1≤t) (thi : t≤2) (hm : t≤m) (hn : t≤n)
    (hu : 2-t≤d-m) (hv : 2-t≤e-n)
    (hp : avoidsTargets (d+e-2) (m+n-t)) :
    t=1 ∧
      ((d+e-2=12 ∧ m+n-1-t=4) ∨ (d+e-2=13 ∧ m+n-1-t=3) ∨
       (d+e-2=14 ∧ m+n-1-t=2) ∨ (d+e-2=15 ∧ m+n-1-t=1) ∨
       (d+e-2=16 ∧ m+n-1-t=0)) ∧
      (d+e-2)+(m+n-1-t) ≤ 16 ∧ 16 ≤ (d+e-2)+2*(m+n-1-t) := by
  have lp := q1_ordinary_palette d m dlo dhi mlo mhi hf hqf exf
  have lq := q1_ordinary_palette e n elo ehi nlo nhi hg hqg exg
  have hh := avoidsTargets_four hp
  rcases lp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl|rfl⟩|⟨rfl,rfl|rfl⟩|⟨rfl,rfl⟩ <;>
    rcases lq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl|rfl⟩|⟨rfl,rfl|rfl⟩|⟨rfl,rfl⟩ <;>
    interval_cases t <;> omega

#print axioms q1_ordinary_star_forces16
end TriangleLift

namespace TriangleLift
variable {V ι : Type*} {G : SimpleGraph V}

structure AvoidsFourTargets (G : SimpleGraph V) (M : V → Bool) (port : V → V → Fin 3) : Prop where
  marked : ∀ v, M v = true → ∀ {x y}, G.Adj v x → G.Adj v y →
    port v x = port v y → x = y
  unmarked : ∀ v, M v = false → ∀ {w}, G.Adj v w → port v w = 0
  noCycle : ∀ t : ℕ, t=4 ∨ t=8 ∨ t=16 ∨ t=32 →
    ¬ ∃ U : List (V × Fin 3), CycleWord (truncatedGraph G M port).Adj U ∧ U.length=t

theorem AvoidsFourTargets.cycle_interval {M : V → Bool} {port : V → V → Fin 3}
    (h : AvoidsFourTargets G M port) {L : List V} (hL : CycleWord G.Adj L) :
    avoidsTargets L.length (L.countP M) := by
  intro t ht hi
  let k := t-(L.length+L.countP M)
  have hk : k ≤ L.countP M := by dsimp [k]; omega
  obtain ⟨U,hU,hUL⟩ := word_lift G M port h.marked h.unmarked hL k hk
  exact h.noCycle t ht ⟨U,hU,by dsimp [k] at hUL; omega⟩

theorem edge_charge_cap {M : V → Bool} {a b : V} {L : List V}
    (hab : a≠b) (ha : a∈L) (hb : b∈L) (hma : M a=true) :
    endpointCharge M a b ≤ L.countP M ∧ 2-endpointCharge M a b ≤ L.length-L.countP M := by
  classical
  by_cases hmb : M b=true
  · let S := (L.filter M).toFinset
    have haS : a ∈ S := List.mem_toFinset.mpr (List.mem_filter.mpr ⟨ha,hma⟩)
    have hbS : b ∈ S := List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hb,hmb⟩)
    have ht := Finset.one_lt_card.mpr ⟨a,haS,b,hbS,hab⟩
    have hlen : S.card ≤ L.countP M := by
      rw [List.countP_eq_length_filter]
      exact List.toFinset_card_le _
    have hh : 2 ≤ L.countP M := by omega
    simp [endpointCharge,hma,hmb,hh]
  · have hmb' : M b=false := by cases hb' : M b <;> simp_all
    have ha' : 1 ≤ L.countP M := by
      by_contra! hl
      have ho := unmarked_face_member (show L.countP M=0 by omega) ha
      simp [hma] at ho
    have hnp : 0 < L.countP (fun v => decide (¬ M v = true)) :=
      List.countP_pos_iff.mpr ⟨b,hb,by simp [hmb']⟩
    have he := List.length_eq_countP_add_countP (l:=L) M
    have hh : 1 ≤ L.length-L.countP M := by omega
    simp [endpointCharge,hma,hmb',ha',hh]

/-- A Q1 cannot have both other holders ordinary (length 4..9 with no
N2, N8 or N9), if the marked truncation avoids the four targets.
All actual face and face-pair interval restrictions are derived. -/
theorem q1_not_all_ordinary_holders (F : CubicFaceSystem G ι) (M : V → Bool)
    (port : V → V → Fin 3) (H : AvoidsFourTargets G M port)
    {q : ι} {o : V} (hQ : (F.word q).length=4) (hM : (F.word q).countP M=1)
    (ho : o∈F.word q) (hmo : M o=true)
    (ordinary : ∀ f : ι, f ≠ q → o∈F.word f →
      4 ≤ (F.word f).length ∧ (F.word f).length ≤ 9 ∧
        ((F.word f).length=9 →
          (F.word f).countP M≠2 ∧ (F.word f).countP M≠8 ∧ (F.word f).countP M≠9)) : False := by
  obtain ⟨f,g,s,C,hC⟩ := q1_holder_boundary F M hQ hM ho hmo
  have hmO := (hC.exactMeet o).mpr (Or.inl rfl)
  have hmS := (hC.exactMeet s).mpr (Or.inr rfl)
  obtain ⟨dlo,dhi,exf⟩ := ordinary f hC.qf.symm hmO.1
  obtain ⟨elo,ehi,exg⟩ := ordinary g hC.qg.symm hmO.2
  have hne : o≠s := by
    obtain ⟨b,hb⟩ := hC.faceF
    have ha := (sector_adjacency G (F.cycle f) hb).1
    intro e
    exact G.loopless.irrefl s (e ▸ ha)
  obtain ⟨hf,hu⟩ := edge_charge_cap hne hmO.1 hmS.1 hmo
  obtain ⟨hg,hv⟩ := edge_charge_cap hne hmO.2 hmS.2 hmo
  have qpair (i : ι) (hneq : q≠i)
      (hUse : ∃ r, faceUses (F.word q) o r ∧ faceUses (F.word i) o r ∧ M r=false) :
      avoidsTargets ((F.word i).length+2) ((F.word i).countP M) := by
    obtain ⟨r,hqr,hir,hr⟩ := hUse
    obtain ⟨B,hB,hl,hm,_⟩ := F.edge_outer M hneq hqr hir
    simp only [hM,hQ,hmo,hr,Bool.false_eq_true,ite_false,ite_true,Nat.add_zero] at hm hl
    have el : B.length=(F.word i).length+2 := by omega
    have em : B.countP M=(F.word i).countP M := by omega
    simpa only [el,em] using H.cycle_interval hB
  have hPair : avoidsTargets ((F.word f).length+(F.word g).length-2)
      ((F.word f).countP M+(F.word g).countP M-endpointCharge M o s) := by
    obtain ⟨B,hB,hl,hm,_⟩ := F.edge_outer M hC.fg hC.faceF hC.faceG
    have el : B.length=(F.word f).length+(F.word g).length-2 := by omega
    have em : B.countP M=(F.word f).countP M+(F.word g).countP M-endpointCharge M o s := by
      unfold endpointCharge
      omega
    simpa only [el,em] using H.cycle_interval hB
  have tt := q1_ordinary_star_forces16 dlo dhi elo ehi hC.holderF List.countP_le_length
    hC.holderG List.countP_le_length (H.cycle_interval (F.cycle f)) (H.cycle_interval (F.cycle g))
    (qpair f hC.qf hC.qFaceF) (qpair g hC.qg hC.qFaceG) exf exg hC.charge.1 hC.charge.2 hf hg hu hv hPair
  apply (H.cycle_interval hC.cycle) 16 (by simp)
  have hL := hC.length
  have hM' := hC.marks
  omega

#print axioms q1_not_all_ordinary_holders
end TriangleLift

