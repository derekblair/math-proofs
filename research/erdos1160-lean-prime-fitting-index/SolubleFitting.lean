import FrattiniGL

namespace SolubleFitting

/-- A group with central commutator subgroup is nilpotent. -/
theorem nilpotent_of_commutator_le_center {G : Type*} [Group G]
    (h : commutator G ≤ Subgroup.center G) : Group.IsNilpotent G := by
  let _ : IsMulCommutative (G ⧸ Subgroup.center G) :=
    Subgroup.Normal.quotient_commutative_iff_commutator_le.mpr h
  exact Group.of_quotient_center_nilpotent inferInstance

/-- Any greatest normal nilpotent subgroup of a soluble group is
self-centralizing. In fact the greatestness premise may be restricted to
normal subgroups with central commutator, as the proof uses only those. -/
theorem self_centralizing_of_classTwo_maximal {G : Type*} [Group G] [Group.IsSolvable G]
    (F : Subgroup G) [F.Normal]
    (greatest : ∀ K : Subgroup G, K.Normal →
      commutator K ≤ Subgroup.center K → K ≤ F) :
    Subgroup.centralizer (F : Set G) ≤ F := by
  let C := Subgroup.centralizer (F : Set G)
  let D := F.subgroupOf C
  let _ : C.Normal := Subgroup.normal_centralizer
  have step (n : ℕ) (h : derivedSeries C (n+1) ≤ D) : derivedSeries C n ≤ D := by
    let H := derivedSeries C n
    let K := H.map C.subtype
    have hKF : commutator K ≤ Subgroup.center K := by
      intro x hx
      apply Subgroup.mem_center_iff.mpr
      intro y
      apply Subtype.ext
      have hxF : (x : G) ∈ F := by
        have hx' : (x : G) ∈ (commutator K).map K.subtype :=
          Subgroup.mem_map_of_mem _ hx
        have hh : (commutator K).map K.subtype =
            (derivedSeries C (n+1)).map C.subtype := by
          rw [Subgroup.map_subtype_commutator, derivedSeries_succ, Subgroup.map_commutator]
        rw [hh] at hx'
        obtain ⟨z,hz,he⟩ := hx'
        exact he ▸ h hz
      have hy : (y : G) ∈ C := Subgroup.map_subtype_le H y.property
      exact (Subgroup.mem_centralizer_iff.mp hy) (x : G) hxF |>.symm
    have hK := greatest K inferInstance hKF
    intro x hx
    exact hK (Subgroup.mem_map_of_mem C.subtype hx)
  have descend : ∀ n, derivedSeries C n ≤ D → derivedSeries C 0 ≤ D := by
    intro n
    induction n with
    | zero => exact id
    | succ n ih => exact fun h => ih (step n h)
  obtain ⟨n,hn⟩ := (inferInstance : Group.IsSolvable C).solvable
  have h := descend n (hn ▸ bot_le)
  intro x hx
  exact h (by rw [derivedSeries_zero]; exact Subgroup.mem_top ⟨x,hx⟩)

theorem self_centralizing_of_greatest_nilpotent {G : Type*} [Group G] [Group.IsSolvable G]
    (F : Subgroup G) [F.Normal]
    (greatest : ∀ K : Subgroup G, K.Normal → Group.IsNilpotent K → K ≤ F) :
    Subgroup.centralizer (F : Set G) ≤ F :=
  self_centralizing_of_classTwo_maximal F
    (fun K hn h => greatest K hn (nilpotent_of_commutator_le_center h))

section Finite

variable {G : Type*} [Group G] [Finite G]

def pCore (p : ℕ) : Subgroup G :=
  ⨆ H : {H : Subgroup G // H.Normal ∧ IsPGroup p H}, H.val

instance pCore_normal (p : ℕ) : (pCore (G := G) p).Normal := by
  let _ : ∀ H : {H : Subgroup G // H.Normal ∧ IsPGroup p H}, H.val.Normal :=
    fun H => H.property.1
  unfold pCore
  infer_instance

omit [Finite G] in
theorem pCore_isPGroup (p : ℕ) : IsPGroup p (pCore (G := G) p) := by
  let _ : ∀ H : {H : Subgroup G // H.Normal ∧ IsPGroup p H}, H.val.Normal :=
    fun H => H.property.1
  apply Sylow.iSup_of_normal
  exact fun H => H.property.2

omit [Finite G] in
theorem le_pCore (p : ℕ) (H : Subgroup G) (hn : H.Normal)
    (hp : IsPGroup p H) : H ≤ pCore (G := G) p :=
  le_iSup (fun K : {K : Subgroup G // K.Normal ∧ IsPGroup p K} => K.val) ⟨H,hn,hp⟩

def fitting : Subgroup G := ⨆ i : ((Nat.card G).primeFactors : Type), pCore (G := G) i.val

instance fitting_normal : (fitting (G := G)).Normal := by
  unfold fitting
  infer_instance

theorem fitting_nilpotent : Group.IsNilpotent (fitting (G := G)) := by
  classical
  let I := ((Nat.card G).primeFactors : Type)
  let H (i : I) := pCore (G := G) i.val
  have pp (i : I) : i.val.Prime := (Nat.mem_primeFactors.mp i.property).1
  have hcomm : Pairwise fun i j : I => ∀ x y : G, x ∈ H i → y ∈ H j → Commute x y := by
    intro i j hne x y hx hy
    let _ : Fact i.val.Prime := ⟨pp i⟩
    let _ : Fact j.val.Prime := ⟨pp j⟩
    have hd : Disjoint (H i) (H j) :=
      IsPGroup.disjoint_of_ne i.val j.val (fun h => hne (Subtype.ext h)) (H i) (H j)
        (pCore_isPGroup i.val) (pCore_isPGroup j.val)
    have hbot : ⁅H i, H j⁆ ≤ ⊥ :=
      (Subgroup.commutator_le_inf (H i) (H j)).trans (disjoint_iff.mp hd).le
    have h := hbot (Subgroup.commutator_mem_commutator hx hy)
    exact commutatorElement_eq_one_iff_mul_comm.mp (Subgroup.mem_bot.mp h)
  let f := Subgroup.noncommPiCoprod hcomm
  have hf : f.range = fitting (G := G) := Subgroup.noncommPiCoprod_range
  let _ : ∀ i : I, Group.IsNilpotent (H i) := fun i =>
    let _ : Fact i.val.Prime := ⟨pp i⟩
    (pCore_isPGroup i.val).isNilpotent
  have hn : Group.IsNilpotent f.range :=
    Group.nilpotent_of_surjective f.rangeRestrict f.rangeRestrict_surjective
  exact hf ▸ hn

/-- A complete list of Sylow subgroups generates a finite group. -/
theorem sylows_generate (P : ∀ i : ((Nat.card G).primeFactors : Type), Sylow i.val G) :
    (⨆ i, (P i : Subgroup G)) = ⊤ := by
  apply Subgroup.index_eq_one.mp
  by_contra hn
  obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd hn
  have hqG : q ∣ Nat.card G := hd.trans (Subgroup.index_dvd_card _)
  let i : ((Nat.card G).primeFactors : Type) :=
    ⟨q, Nat.mem_primeFactors.mpr ⟨hq,hqG,Nat.card_pos.ne'⟩⟩
  let _ : Fact i.val.Prime := ⟨hq⟩
  exact (P i).not_dvd_index (hd.trans
    (Subgroup.index_dvd_of_le (le_iSup (fun j => (P j : Subgroup G)) i)))

theorem le_fitting (K : Subgroup G) (hn : K.Normal) (hNil : Group.IsNilpotent K) :
    K ≤ fitting (G := G) := by
  let _ : K.Normal := hn
  let I := ((Nat.card K).primeFactors : Type)
  let P (i : I) : Sylow i.val K := Sylow.nonempty.some
  have half : (⨆ i, (P i : Subgroup K)) ≤ (fitting (G := G)).comap K.subtype := by
    apply iSup_le
    intro i
    let _ : Fact i.val.Prime := ⟨(Nat.mem_primeFactors.mp i.property).1⟩
    have hNormal : ∀ (q : ℕ) (_hq : Fact q.Prime) (S : Sylow q K), (S : Subgroup K).Normal :=
      ((Group.isNilpotent_of_finite_tfae (G := K)).out 1 4).mp hNil
    let _ : (P i : Subgroup K).Characteristic :=
      (P i).characteristic_of_normal (hNormal i.val inferInstance (P i))
    let H := (P i : Subgroup K).map K.subtype
    have hH : IsPGroup i.val H := (P i).isPGroup'.map K.subtype
    have hToCore := le_pCore i.val H inferInstance hH
    have hprime := Nat.mem_primeFactors.mp i.property
    let j : ((Nat.card G).primeFactors : Type) :=
      ⟨i.val, Nat.mem_primeFactors.mpr
        ⟨hprime.1, hprime.2.1.trans (Subgroup.card_subgroup_dvd_card K), Nat.card_pos.ne'⟩⟩
    have hToFit : pCore (G := G) i.val ≤ fitting (G := G) :=
      le_iSup (fun j : ((Nat.card G).primeFactors : Type) => pCore (G := G) j.val) j
    exact Subgroup.map_le_iff_le_comap.mp (hToCore.trans hToFit)
  intro x hx
  have hxTop : (⟨x,hx⟩ : K) ∈ (⊤ : Subgroup K) := Subgroup.mem_top _
  exact half (sylows_generate P |>.symm ▸ hxTop)

theorem fitting_self_centralizing [Group.IsSolvable G] :
    Subgroup.centralizer (fitting (G := G) : Set G) ≤ fitting (G := G) :=
  self_centralizing_of_greatest_nilpotent fitting le_fitting

theorem fitting_quotient_divisibility [Group.IsSolvable G]
    (P : ∀ i : ((Nat.card (fitting (G := G))).primeFactors : Type),
      Sylow (i : ℕ) (fitting (G := G))) :
    ∃ h s : ((Nat.card (fitting (G := G))).primeFactors : Type) → ℕ,
      (∀ i, Nat.card (P i : Subgroup (fitting (G := G))) = (i : ℕ)^(h i)) ∧
      (∀ i, Nat.card ((P i : Subgroup (fitting (G := G))) ⧸
        frattini (P i : Subgroup (fitting (G := G)))) = (i : ℕ)^(s i)) ∧
      Nat.card (G ⧸ fitting (G := G)) ∣
        ∏ i : ((Nat.card (fitting (G := G))).primeFactors : Type),
        (i : ℕ)^((s i)*(h i-s i)) *
          (∏ j : Fin (s i), ((i : ℕ)^(s i) - (i : ℕ)^(j : ℕ))) :=
  FrattiniGL.nilpotent_quotient_divisibility fitting fitting_self_centralizing
    fitting_nilpotent P

end Finite

end SolubleFitting
