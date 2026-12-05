import OneSatellite

namespace HubEmbedding
variable {V : Type*} [DecidableEq V] (a : V → V → Prop) [DecidableRel a]

theorem low_side_cross_count [Fintype V] (ha : IsTournament a) (H : Finset V)
    (p : V) (hp : p ∉ H) (d : ℕ) (hd : 3 ≤ d)
    (hH : H.card = 2*d-2 ∨ H.card = 2*d-1)
    (hb : ∀ v ∈ H, inScore a Finset.univ v ≤ d-1) :
    (if H.card = 2*d-1 then H.card else d-1) ≤ inScore a H p := by
  let B := H.filter fun v => a p v
  have hpoint (v : V) (hv : v ∈ H) :
      inScore a H v + (if a p v then 1 else 0) ≤ d-1 := by
    have hm := inScore_mono a (Finset.subset_univ (insert p H)) v
    have he : inScore a (insert p H) v =
        inScore a H v + (if a p v then 1 else 0) := by
      unfold inScore
      rw [Finset.filter_insert]
      by_cases hv' : a p v
      · simp only [ite_eq_left hv']
        rw [Finset.card_insert_of_notMem (fun h => hp (Finset.mem_filter.mp h).1)]
      · simp [hv']
    rw [he] at hm
    exact hm.trans (hb v hv)
  have hsum : (∑ v ∈ H, inScore a H v) + B.card ≤ H.card*(d-1) := by
    rw [show B.card = ∑ v ∈ H, if a p v then 1 else 0 by exact Finset.card_filter _ _]
    rw [← Finset.sum_add_distrib]
    calc
      _ ≤ ∑ _v ∈ H, (d-1) := Finset.sum_le_sum hpoint
      _ = _ := by simp
  have hpart : inScore a H p + B.card = H.card := by
    unfold inScore
    have eq : H.filter (fun v => a p v) = H.filter (fun v => ¬ a v p) := by
      ext v
      simp only [Finset.mem_filter]
      exact and_congr_right fun hv => ha.orient (fun e => hp (e ▸ hv))
    dsimp [B]
    rw [eq]
    exact Finset.card_filter_add_card_filter_not _
  have hs := twice_scoreSum a ha H
  have hmul : 2 * (H.card * (d-1)) = H.card * (2*d-2) := by
    rw [show 2 * (H.card * (d-1)) = H.card * (2 * (d-1)) by ring,
      Nat.mul_sub_left_distrib 2, Nat.mul_one]
  have hcap : H.card * (H.card-1) + 2*B.card ≤ H.card*(2*d-2) := by
    omega
  rcases hH with hc|hc
  · have hc' : H.card - 1 = 2*d-3 := by omega
    have he : H.card * (2*d-2) = H.card * (2*d-3) + H.card := by
      have hh : 2*d-2 = (2*d-3)+1 := by omega
      rw [hh, Nat.mul_add, Nat.mul_one]
    rw [hc', he] at hcap
    have hne : H.card ≠ 2*d-1 := by omega
    simp only [ite_eq_right hne]
    omega
  · have hc' : H.card - 1 = 2*d-2 := by omega
    rw [hc'] at hcap
    simp only [ite_eq_left hc]
    omega

theorem in_out_scores (ha : IsTournament a) (L : Finset V) (p : V) (hp : p ∈ L) :
    inScore a L p + inScore (fun v w => a w v) L p = L.card - 1 := by
  let I := L.filter fun v => a v p
  let O := L.filter fun v => a p v
  have hdj : Disjoint I O := by
    apply Finset.disjoint_left.mpr
    intro v hv hv'
    exact IsTournament.noReverse a ha (Finset.mem_filter.mp hv).2 (Finset.mem_filter.mp hv').2
  have he : I ∪ O = L.erase p := by
    ext v
    simp only [I, O, Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro (⟨hm, harc⟩|⟨hm, harc⟩)
      all_goals exact ⟨fun e => ha.loopless p (e ▸ harc), hm⟩
    · rintro ⟨hne, hm⟩
      by_cases a' : a v p
      · exact Or.inl ⟨hm, a'⟩
      · exact Or.inr ⟨hm, (ha.orient hne.symm).mpr a'⟩
  change I.card + O.card = L.card - 1
  rw [← Finset.card_union_of_disjoint hdj, he, Finset.card_erase_of_mem hp]

theorem has_edge (ha : IsTournament a) (S : Finset V) (hc : 2 ≤ S.card) :
    ∃ x ∈ S, ∃ y ∈ S, a x y := by
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  obtain ⟨y,hy⟩ := Finset.card_pos.mp (show 0 < (S.erase x).card by
    rw [Finset.card_erase_of_mem hx]; omega)
  obtain ⟨hn,hy⟩ := Finset.mem_erase.mp hy
  by_cases h : a y x
  · exact ⟨y,hy,x,hx,h⟩
  · exact ⟨x,hx,y,hy,(ha.orient hn.symm).mpr h⟩

theorem exists_high_score (ha : IsTournament a) {S : Finset V} {k : ℕ}
    (hk : 0 < k) (hS : 2*k ≤ S.card) : ∃ q ∈ S, k ≤ inScore a S q := by
  by_contra! h
  have hb := card_le_of_scores_le a ha S (k-1) (fun q hq => by have hh := h q hq; omega)
  omega
end HubEmbedding

namespace HubEmbedding
variable {V : Type*} [DecidableEq V] (a : V → V → Prop) [DecidableRel a]

structure FourSeats (S : Finset V) (b : Bool) where
  q : V
  y : V
  x : V
  z : V
  mq : q ∈ S
  my : y ∈ S
  mx : x ∈ S
  mz : z ∈ S
  nq : y ≠ q
  nxq : x ≠ q
  nxy : x ≠ y
  nzq : z ≠ q
  nzy : z ≠ y
  nzx : z ≠ x
  ax : a x q
  az : a z (if b then y else q)

theorem avoid_two_card (S : Finset V) (x z : V) :
    S.card - 2 ≤ ((S.erase x).erase z).card := by
  have h (T : Finset V) (v : V) : T.card - 1 ≤ (T.erase v).card := by
    by_cases he : v ∈ T
    · rw [Finset.card_erase_of_mem he]
    · rw [Finset.erase_eq_of_notMem he]; omega
  have h₁ := h S x
  have h₂ := h (S.erase x) z
  omega

theorem four_seats (ha : IsTournament a) (S : Finset V) (hS : 4 ≤ S.card)
    (b : Bool) : Nonempty (FourSeats a S b) := by
  cases b
  · obtain ⟨q,hq,hq'⟩ := exists_high_score a ha (S:=S) (k:=2) (by decide) hS
    let I := S.filter fun v => a v q
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < I.card by change 2 ≤ I.card at hq'; omega)
    obtain ⟨z,hz⟩ := Finset.card_pos.mp (show 0 < (I.erase x).card by
      rw [Finset.card_erase_of_mem hx]; change 2 ≤ I.card at hq'; omega)
    obtain ⟨nzx,hz⟩ := Finset.mem_erase.mp hz
    obtain ⟨hx,hxq⟩ := Finset.mem_filter.mp hx
    obtain ⟨hz,hzq⟩ := Finset.mem_filter.mp hz
    have nxq : x ≠ q := fun e => ha.loopless q (e ▸ hxq)
    have nzq : z ≠ q := fun e => ha.loopless q (e ▸ hzq)
    let U := ((S.erase q).erase x).erase z
    have hU : 0 < U.card := by
      have hu := avoid_two_card (S.erase q) x z
      rw [Finset.card_erase_of_mem hq] at hu
      change 0 < (((S.erase q).erase x).erase z).card
      omega
    obtain ⟨y,hy⟩ := Finset.card_pos.mp hU
    obtain ⟨nyz,hy⟩ := Finset.mem_erase.mp hy
    obtain ⟨nyx,hy⟩ := Finset.mem_erase.mp hy
    obtain ⟨nyq,hy⟩ := Finset.mem_erase.mp hy
    exact ⟨⟨q,y,x,z,hq,hy,hx,hz,nyq,nxq,nyx.symm,nzq,nyz.symm,nzx,hxq,hzq⟩⟩
  · obtain ⟨x,hx,q,hq,hxq⟩ := has_edge a ha S (by omega)
    let U := (S.erase q).erase x
    obtain ⟨z,hz,y,hy,hzy⟩ := has_edge a ha U (by dsimp [U]; have hu := avoid_two_card S q x; omega)
    obtain ⟨nzx,hz⟩ := Finset.mem_erase.mp hz
    obtain ⟨nzq,hz⟩ := Finset.mem_erase.mp hz
    obtain ⟨nyx,hy⟩ := Finset.mem_erase.mp hy
    obtain ⟨nyq,hy⟩ := Finset.mem_erase.mp hy
    have nxq : x ≠ q := fun e => ha.loopless q (e ▸ hxq)
    have nzy : z ≠ y := fun e => ha.loopless y (e ▸ hzy)
    exact ⟨⟨q,y,x,z,hq,hy,hx,hz,nyq,nxq,nyx.symm,nzq,nzy,nzx,hxq,hzy⟩⟩

structure TwoSatelliteSeats (d k : ℕ) (b : Bool) where
  p : V
  q : V
  y : V
  x : V
  z : V
  A : Finset V
  R : Finset V
  dA : d ≤ A.card
  kR : k ≤ R.card
  apq : a p q
  apy : a p y
  axq : a x q
  azq : a z (if b then y else q)
  neCore : List.Nodup [p,q,y,x,z]
  leafArcs : ∀ v ∈ A, a v p
  childArcs : ∀ v ∈ R, a p v
  satNotA : x ∉ A ∧ z ∉ A
  coreNotR : q ∉ R ∧ y ∉ R ∧ x ∉ R ∧ z ∉ R

theorem not_mem_erase₂ (S : Finset V) (u v : V) :
    u ∉ (S.erase u).erase v ∧ v ∉ (S.erase u).erase v :=
  ⟨fun h => Finset.notMem_erase u S (Finset.mem_erase.mp h).2, Finset.notMem_erase _ _⟩

end HubEmbedding

namespace HubEmbedding
variable {V : Type*} [DecidableEq V] (a : V → V → Prop) [DecidableRel a]

theorem two_satellite_seats [Fintype V] (ha : IsTournament a) {d k : ℕ}
    (hd : 3 ≤ d) (hm : 2*(d+k+2)+1 ≤ Fintype.card V) (b : Bool) :
    Nonempty (TwoSatelliteSeats a d k b) := by
  classical
  let P (v : V) := d ≤ inScore a Finset.univ v
  let H := Finset.univ.filter fun v => ¬ P v
  let L := Finset.univ.filter P
  let B (p : V) := L.filter fun v => a p v
  have hHo (v : V) (hv : v ∈ H) : inScore a Finset.univ v ≤ d-1 := by
    have hg : ¬ d ≤ inScore a Finset.univ v := (Finset.mem_filter.mp hv).2
    omega
  have hH := card_le_of_scores_le a ha H (d-1) (fun v hv =>
    (inScore_mono a (Finset.subset_univ H) v).trans (hHo v hv))
  have hSum : L.card + H.card = Fintype.card V := by
    simpa only [L, H, Finset.card_univ] using
      (Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V)) P)
  have hL : 2*(k+2) ≤ L.card := by omega
  have hDis : Disjoint H L :=
    Finset.disjoint_left.mpr fun _ hv hv' => (Finset.mem_filter.mp hv).2 (Finset.mem_filter.mp hv').2
  by_cases h : ∃ p ∈ L, k+4 ≤ (B p).card
  · obtain ⟨p, hp, hBp⟩ := h
    obtain ⟨c⟩ := four_seats a ha (B p) (by omega) b
    let A := Finset.univ.filter fun v => a v p
    let S := ((B p).erase c.q).erase c.y
    let R := (S.erase c.x).erase c.z
    have hR : k ≤ R.card := by
      have hs := avoid_two_card (B p) c.q c.y
      have hr := avoid_two_card S c.x c.z
      change (B p).card - 2 ≤ S.card at hs
      change S.card - 2 ≤ R.card at hr
      omega
    have get (v : V) (hv : v ∈ B p) : a p v := (Finset.mem_filter.mp hv).2
    have nep (v : V) (hv : v ∈ B p) : p ≠ v := fun e => ha.loopless v (e ▸ get v hv)
    have notA (v : V) (hv : v ∈ B p) : v ∉ A := fun e =>
      IsTournament.noReverse a ha (get v hv) (Finset.mem_filter.mp e).2
    have nr := not_mem_erase₂ S c.x c.z
    have ns := not_mem_erase₂ (B p) c.q c.y
    have sub : R ⊆ S := fun v hv => (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).2
    refine ⟨⟨p,c.q,c.y,c.x,c.z,A,R,(Finset.mem_filter.mp hp).2,hR,get _ c.mq,get _ c.my,
      c.ax,c.az,?_,?_,?_,⟨notA _ c.mx,notA _ c.mz⟩,⟨?_,?_,nr.1,nr.2⟩⟩⟩
    · simp [nep _ c.mq, nep _ c.my, nep _ c.mx, nep _ c.mz,
        c.nq.symm,c.nxq.symm,c.nzq.symm,c.nxy.symm,c.nzy.symm,c.nzx.symm]
    · intro v hv
      exact (Finset.mem_filter.mp hv).2
    · intro v hv
      exact get _ (Finset.mem_erase.mp (Finset.mem_erase.mp (sub hv)).2).2
    · exact fun hv => ns.1 (sub hv)
    · exact fun hv => ns.2 (sub hv)
  · push Not at h
    have hB (p : V) (hp : p ∈ L) : inScore (fun v w => a w v) L p ≤ k+3 := by
      have hg := h p hp
      change (B p).card < k+4 at hg
      change (B p).card ≤ _
      omega
    have hLb := card_le_of_scores_le (fun v w => a w v) (ha.reverse a) L (k+3) hB
    have hH' : H.card = 2*d-2 ∨ H.card = 2*d-1 := by omega
    have hLow (p : V) (hp : p ∈ L) :
        (if H.card = 2*d-1 then H.card else d-1) ≤ inScore a H p :=
      low_side_cross_count a ha H p
        (fun hh => Finset.disjoint_left.mp hDis hh hp) d hd hH' hHo
    have cross (p : V) (hp : p ∈ L) : 2 ≤ inScore a H p := by
      have hl := hLow p hp
      split at hl <;> omega
    obtain ⟨p,hp,hpB⟩ := exists_high_score (fun v w => a w v) (ha.reverse a)
      (S:=L) (k:=k+2) (by omega) hL
    change k+2 ≤ (B p).card at hpB
    obtain ⟨q,hq,y,hy,hqy⟩ := has_edge a ha (B p) (by omega)
    have hqL := (Finset.mem_filter.mp hq).1
    have hyL := (Finset.mem_filter.mp hy).1
    have hpq := (Finset.mem_filter.mp hq).2
    have hpy := (Finset.mem_filter.mp hy).2
    have hqt : (if b then y else q) ∈ L := by cases b <;> assumption
    let X := H.filter fun v => a v q
    let Z := H.filter fun v => a v (if b then y else q)
    have hX : 2 ≤ X.card := cross q hqL
    have hZ : 2 ≤ Z.card := cross _ hqt
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < X.card by omega)
    obtain ⟨z,hz⟩ := Finset.card_pos.mp (show 0 < (Z.erase x).card by
      by_cases hh : x ∈ Z
      · rw [Finset.card_erase_of_mem hh]; omega
      · rw [Finset.erase_eq_of_notMem hh]; omega)
    obtain ⟨hzx,hz⟩ := Finset.mem_erase.mp hz
    obtain ⟨hxH,hxq⟩ := Finset.mem_filter.mp hx
    obtain ⟨hzH,hzq⟩ := Finset.mem_filter.mp hz
    have hpIn : d+2 ≤ inScore a Finset.univ p := by
      rcases hH' with hh|hh
      · have hcL : L.card = 2*(k+3)+1 := by omega
        have hreg := score_saturation (fun v w => a w v) (ha.reverse a) L
          (k+3) hcL hB p hp
        have his := in_out_scores a ha L p hp
        have his' : k+3-1 ≤ inScore a L p := by omega
        have hcnt := hLow p hp
        have hn : H.card ≠ 2*d-1 := by omega
        simp only [ite_eq_right hn] at hcnt
        let I := H.filter fun v => a v p
        let J := L.filter fun v => a v p
        have hdj : Disjoint I J := by
          apply Finset.disjoint_left.mpr
          intro v hv hv'
          exact Finset.disjoint_left.mp hDis (Finset.mem_filter.mp hv).1 (Finset.mem_filter.mp hv').1
        have hle : (I ∪ J).card ≤ inScore a Finset.univ p := by
          apply Finset.card_le_card
          intro v hv
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
          rcases Finset.mem_union.mp hv with hv|hv <;> exact (Finset.mem_filter.mp hv).2
        rw [Finset.card_union_of_disjoint hdj] at hle
        change inScore a H p + inScore a L p ≤ _ at hle
        omega
      · have hcnt := hLow p hp
        simp only [ite_eq_left hh] at hcnt
        have hle := inScore_mono a (Finset.subset_univ H) p
        omega
    let I := Finset.univ.filter fun v => a v p
    let A := (I.erase x).erase z
    let R := ((B p).erase q).erase y
    have hIA : d ≤ A.card := by
      have hh := avoid_two_card I x z
      change I.card - 2 ≤ A.card at hh
      change d+2 ≤ I.card at hpIn
      omega
    have hRR : k ≤ R.card := by
      have hh := avoid_two_card (B p) q y
      change (B p).card - 2 ≤ R.card at hh
      omega
    have hsub : R ⊆ B p := fun _ hv => (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).2
    have sep {u v : V} (hu : u ∈ L) (hv : v ∈ H) : u ≠ v :=
      fun e => Finset.disjoint_left.mp hDis hv (e ▸ hu)
    have ePQ : p ≠ q := fun e => ha.loopless q (e ▸ hpq)
    have ePY : p ≠ y := fun e => ha.loopless y (e ▸ hpy)
    have eQY : q ≠ y := fun e => ha.loopless y (e ▸ hqy)
    have hnr := not_mem_erase₂ (B p) q y
    refine ⟨⟨p,q,y,x,z,A,R,hIA,hRR,hpq,hpy,hxq,hzq,?_,?_,?_,
      not_mem_erase₂ I x z,⟨hnr.1,hnr.2,?_,?_⟩⟩⟩
    · simp [ePQ,ePY,eQY,sep hp hxH,sep hp hzH,sep hqL hxH,sep hqL hzH,
        sep hyL hxH,sep hyL hzH,hzx.symm]
    · intro v hv
      exact (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).2).2
    · intro v hv
      exact (Finset.mem_filter.mp (hsub hv)).2
    · intro hx'
      exact Finset.disjoint_left.mp hDis hxH (Finset.mem_filter.mp (hsub hx')).1
    · intro hz'
      exact Finset.disjoint_left.mp hDis hzH (Finset.mem_filter.mp (hsub hz')).1

end HubEmbedding

namespace HubEmbedding
variable {V : Type*} [DecidableEq V] (a : V → V → Prop) [DecidableRel a]

/-- The inner four distinguished cases are x, z, q, y in order. -/
abbrev TwoSatelliteVertex (d k : ℕ) :=
  Option (Fin d ⊕ Option (Option (Option (Option (Fin k)))))

def TwoSatelliteArc {d k : ℕ} (b : Bool) :
    TwoSatelliteVertex d k → TwoSatelliteVertex d k → Prop
  | some (.inl _), none => True
  | none, some (.inr (some (some _))) => True
  | some (.inr none), some (.inr (some (some none))) => True
  | some (.inr (some none)), some (.inr (some (some none))) => b = false
  | some (.inr (some none)), some (.inr (some (some (some none)))) => b = true
  | _, _ => False

/-- Two satellites enter the same child if b=false; distinct children if b=true.
There are r=k+2 outward children and d≥3 inward leaves. -/
theorem two_satellites_two_n_sub_five [Fintype V] (ha : IsTournament a) {d k : ℕ}
    (hd : 3 ≤ d) (b : Bool)
    (hm : 2 * Fintype.card (TwoSatelliteVertex d k) - 5 ≤ Fintype.card V) :
    ∃ f : TwoSatelliteVertex d k ↪ V, ∀ {u v}, TwoSatelliteArc b u v → a (f u) (f v) := by
  simp only [TwoSatelliteVertex, Fintype.card_option, Fintype.card_sum, Fintype.card_fin] at hm
  have hm' : 2*(d+k+2)+1 ≤ Fintype.card V := by omega
  obtain ⟨⟨p,q,y,x,z,A,R,hA,hR,hpq,hpy,hxq,hzq,hn,hAp,hpR,⟨hxA,hzA⟩,⟨hqR,hyR,hxR,hzR⟩⟩⟩ :=
    two_satellite_seats a ha hd hm' b
  obtain ⟨fA⟩ : Nonempty (Fin d ↪ A) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_fin, Fintype.card_coe]
    exact hA
  obtain ⟨fR⟩ : Nonempty (Fin k ↪ R) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_fin, Fintype.card_coe]
    exact hR
  let f : TwoSatelliteVertex d k → V
    | none => p
    | some (.inl i) => (fA i).1
    | some (.inr none) => x
    | some (.inr (some none)) => z
    | some (.inr (some (some none))) => q
    | some (.inr (some (some (some none)))) => y
    | some (.inr (some (some (some (some j))))) => (fR j).1
  have hAi (i : Fin d) : a (fA i).1 p := hAp _ (fA i).2
  have hRj (j : Fin k) : a p (fR j).1 := hpR _ (fR j).2
  have nAp (i : Fin d) : (fA i).1 ≠ p :=
    fun e => ha.loopless p (e ▸ hAi i)
  have nRp (j : Fin k) : (fR j).1 ≠ p :=
    fun e => ha.loopless p (e ▸ hRj j)
  have nAx (i : Fin d) : (fA i).1 ≠ x :=
    fun e => hxA (e ▸ (fA i).2)
  have nAz (i : Fin d) : (fA i).1 ≠ z :=
    fun e => hzA (e ▸ (fA i).2)
  have nRx (j : Fin k) : (fR j).1 ≠ x :=
    fun e => hxR (e ▸ (fR j).2)
  have nRz (j : Fin k) : (fR j).1 ≠ z :=
    fun e => hzR (e ▸ (fR j).2)
  have nRq (j : Fin k) : (fR j).1 ≠ q :=
    fun e => hqR (e ▸ (fR j).2)
  have nRy (j : Fin k) : (fR j).1 ≠ y :=
    fun e => hyR (e ▸ (fR j).2)
  have nAq (i : Fin d) : (fA i).1 ≠ q :=
    fun e => IsTournament.noReverse a ha hpq (e ▸ hAi i)
  have nAy (i : Fin d) : (fA i).1 ≠ y :=
    fun e => IsTournament.noReverse a ha hpy (e ▸ hAi i)
  have nAR (i : Fin d) (j : Fin k) : (fA i).1 ≠ (fR j).1 :=
    fun e => IsTournament.noReverse a ha (hRj j) (e ▸ hAi i)
  have hAf (i i' : Fin d) (e : (fA i).1 = (fA i').1) : i = i' :=
    fA.injective (Subtype.ext e)
  have hRf (i i' : Fin k) (e : (fR i).1 = (fR i').1) : i = i' :=
    fR.injective (Subtype.ext e)
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_false_eq_true,
    not_or] at hn
  have npq : p ≠ q := by tauto
  have npy : p ≠ y := by tauto
  have npx : p ≠ x := by tauto
  have npz : p ≠ z := by tauto
  have nqy : q ≠ y := by tauto
  have nqx : q ≠ x := by tauto
  have nqz : q ≠ z := by tauto
  have nyx : y ≠ x := by tauto
  have nyz : y ≠ z := by tauto
  have nxz : x ≠ z := by tauto
  have hf : Function.Injective f := by
    intro u v huv
    rcases u with _ | (i | (_ | (_ | (_ | (_ | j))))) <;>
      rcases v with _ | (i' | (_ | (_ | (_ | (_ | j'))))) <;>
      simp only [f] at huv
    · rfl
    · exact False.elim (nAp i' huv.symm)
    · exact False.elim (npx huv)
    · exact False.elim (npz huv)
    · exact False.elim (npq huv)
    · exact False.elim (npy huv)
    · exact False.elim (nRp j' huv.symm)
    · exact False.elim (nAp i huv)
    · exact congrArg (fun t => some (Sum.inl t)) (hAf i i' huv)
    · exact False.elim (nAx i huv)
    · exact False.elim (nAz i huv)
    · exact False.elim (nAq i huv)
    · exact False.elim (nAy i huv)
    · exact False.elim (nAR i j' huv)
    · exact False.elim (npx huv.symm)
    · exact False.elim (nAx i' huv.symm)
    · rfl
    · exact False.elim (nxz huv)
    · exact False.elim (nqx huv.symm)
    · exact False.elim (nyx huv.symm)
    · exact False.elim (nRx j' huv.symm)
    · exact False.elim (npz huv.symm)
    · exact False.elim (nAz i' huv.symm)
    · exact False.elim (nxz huv.symm)
    · rfl
    · exact False.elim (nqz huv.symm)
    · exact False.elim (nyz huv.symm)
    · exact False.elim (nRz j' huv.symm)
    · exact False.elim (npq huv.symm)
    · exact False.elim (nAq i' huv.symm)
    · exact False.elim (nqx huv)
    · exact False.elim (nqz huv)
    · rfl
    · exact False.elim (nqy huv)
    · exact False.elim (nRq j' huv.symm)
    · exact False.elim (npy huv.symm)
    · exact False.elim (nAy i' huv.symm)
    · exact False.elim (nyx huv)
    · exact False.elim (nyz huv)
    · exact False.elim (nqy huv.symm)
    · rfl
    · exact False.elim (nRy j' huv.symm)
    · exact False.elim (nRp j huv)
    · exact False.elim (nAR i' j huv.symm)
    · exact False.elim (nRx j huv)
    · exact False.elim (nRz j huv)
    · exact False.elim (nRq j huv)
    · exact False.elim (nRy j huv)
    · exact congrArg (fun t => some (Sum.inr (some (some (some (some t)))))) (hRf j j' huv)
  refine ⟨⟨f,hf⟩,?_⟩
  intro u v huv
  rcases u with _ | (_ | (_ | (_ | (_ | (_ | _))))) <;>
    rcases v with _ | (_ | (_ | (_ | (_ | (_ | _))))) <;>
    simp only [TwoSatelliteArc] at huv <;>
    first | contradiction | exact hpq | exact hpy | exact hxq | exact hAi _
          | exact hRj _ | subst b; exact hzq

#print axioms two_satellites_two_n_sub_five
end HubEmbedding

