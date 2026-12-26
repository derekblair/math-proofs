import HigmanCocycle

namespace Higman
abbrev V2 (m : ℕ) := Fin m → ZMod 2
abbrev GL2 (m : ℕ) := V2 m ≃ₗ[ZMod 2] V2 m

def extIsoSetoid {I : Type*} {m n : ℕ} (B : I → Cocycle (V2 m) (V2 n)) : Setoid I where
  r i j := Nonempty (Ext (B i) ≃* Ext (B j))
  iseqv := ⟨fun _ => ⟨MulEquiv.refl _⟩, fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩⟩

theorem coefficient_orbit_bound {I : Type*} [Finite I] (m n : ℕ)
    (B : I → Cocycle (V2 m) (V2 n))
    (hspan : ∀ i, Subgroup.closure (Set.range fun v => Multiplicative.ofAdd ((B i).B v v)) = ⊤)
    (huniq : Function.Injective (fun i v => (B i).B v v)) :
    Nat.card I ≤ Nat.card (Quotient (extIsoSetoid B)) * (Nat.card (GL2 m) * Nat.card (GL2 n)) := by
  classical
  let q : I → Quotient (extIsoSetoid B) := Quotient.mk _
  have hq : Function.Surjective q := Quotient.mk_surjective
  let repr := hq.hasRightInverse.choose
  have hrepr : Function.RightInverse repr q := hq.hasRightInverse.choose_spec
  let : ∀ i, Finite (Ext (B i)) := fun i =>
    Finite.of_injective (fun x : Ext (B i) => (x.v,x.w)) (fun _ _ h =>
      Ext.ext' _ (congrArg Prod.fst h) (congrArg Prod.snd h))
  have equiv (i : I) : ∃ (f : GL2 m) (g : GL2 n), ∀ v,
      g ((B (repr (q i))).B v v) = (B i).B (f v) (f v) := by
    have hi : q (repr (q i)) = q i := hrepr _
    obtain ⟨e⟩ := Quotient.exact hi
    exact induced_GL_equivalence m n e (hspan _) (hspan _)
  choose f g hfg using equiv
  let : Finite (GL2 m) := Finite.of_injective (fun z : GL2 m => (z : V2 m → V2 m))
    (fun _ _ h => LinearEquiv.ext fun a => congrFun h a)
  let : Finite (GL2 n) := Finite.of_injective (fun z : GL2 n => (z : V2 n → V2 n))
    (fun _ _ h => LinearEquiv.ext fun a => congrFun h a)
  let : Finite (Quotient (extIsoSetoid B)) := Finite.of_surjective q hq
  have hb := Nat.card_le_card_of_injective (fun i => (q i, f i, g i)) (by
    intro i j he
    have hqij : q i = q j := congrArg Prod.fst he
    have hf : f i = f j := congrArg (fun x => x.2.1) he
    have hg : g i = g j := congrArg (fun x => x.2.2) he
    apply huniq
    funext v
    obtain ⟨u,rfl⟩ := (f i).surjective v
    change (B i).B (f i u) (f i u) = (B j).B (f i u) (f i u)
    rw [← hfg i, hqij, hg, hfg j, hf])
  rwa [Nat.card_prod, Nat.card_prod] at hb


open scoped BigOperators

def matrixB {m n : ℕ} (A : Fin m → Fin m → V2 n) :
    V2 m →+ (V2 m →+ V2 n) :=
  AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (fun y =>
    ∑ i, ∑ j, (x i * y j) • A i j) (by
      intro y z
      simp only [Pi.add_apply, mul_add, add_smul, Finset.sum_add_distrib])) (by
    intro x y
    apply AddMonoidHom.ext
    intro z
    funext k
    change (∑ i, ∑ j, ((x+y) i * z j) • A i j) k =
      ((∑ i, ∑ j, (x i * z j) • A i j) + (∑ i, ∑ j, (y i * z j) • A i j)) k
    simp only [Pi.add_apply, add_mul, add_smul, Finset.sum_add_distrib])

theorem coord_two {m : ℕ} (x : V2 m) : x+x=0 := by
  funext i
  change x i + x i = 0
  rw [← two_mul]
  rw [show (2 : ZMod 2) = 0 from ZMod.natCast_self 2, zero_mul]

def matrixC {m n : ℕ} (A : Fin m → Fin m → V2 n) : Cocycle (V2 m) (V2 n) :=
  ⟨matrixB A, coord_two, coord_two⟩

theorem matrix_basis {m n : ℕ} (A : Fin m → Fin m → V2 n) (i j : Fin m) :
    matrixB A ((Pi.single i 1 : V2 m)) ((Pi.single j 1 : V2 m)) = A i j := by
  classical
  change (∑ k, ∑ l, ((Pi.single i 1 : V2 m) k * (Pi.single j 1 : V2 m) l) • A k l) = _
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro b _ h
      simp [Pi.single_eq_of_ne h]
    · simp
  · intro b _ h
    simp [Pi.single_eq_of_ne h]
  · simp

theorem triangular_unique {m n : ℕ}
    {A D : Fin m → Fin m → V2 n}
    (hA : ∀ i j, j < i → A i j = 0) (hD : ∀ i j, j < i → D i j = 0)
    (h : ∀ x, matrixB A x x = matrixB D x x) : A = D := by
  funext i j
  rcases lt_trichotomy i j with hij | rfl | hji
  · let u : V2 m := Pi.single i 1
    let v : V2 m := Pi.single j 1
    have hi : A i i = D i i := (matrix_basis A i i).symm.trans ((h u).trans (matrix_basis D i i))
    have hj : A j j = D j j := (matrix_basis A j j).symm.trans ((h v).trans (matrix_basis D j j))
    have hh := h (u+v)
    simp only [map_add, AddMonoidHom.add_apply] at hh
    dsimp only [u,v] at hh
    simp only [matrix_basis, hA _ _ hij, hD _ _ hij, add_zero, hi, hj] at hh
    exact add_right_cancel (add_left_cancel hh)
  · simpa only [matrix_basis] using h (Pi.single i 1)
  · rw [hA _ _ hji, hD _ _ hji]


abbrev Upper (m : ℕ) := {z : Fin m × Fin m // z.1 ≤ z.2}
def Free {m n : ℕ} (e : Fin n ↪ Fin m) := {z : Upper m // ¬ ∃ k, z.1 = (e k,e k)}
noncomputable instance {m n : ℕ} (e : Fin n ↪ Fin m) : Fintype (Free e) := by
  classical
  unfold Free
  infer_instance

noncomputable def familyMatrix {m n : ℕ} (e : Fin n ↪ Fin m)
    (p : GL2 n × (Free e → V2 n)) (i j : Fin m) : V2 n := by
  classical
  exact if hu : i ≤ j then
    if hd : ∃ k, (i,j) = (e k,e k) then p.1 (Pi.single hd.choose 1)
    else p.2 ⟨⟨(i,j),hu⟩,hd⟩
  else 0

theorem familyDiag {m n : ℕ} (e : Fin n ↪ Fin m)
    (p : GL2 n × (Free e → V2 n)) (k : Fin n) :
    familyMatrix e p (e k) (e k) = p.1 (Pi.single k 1) := by
  classical
  have hd : ∃ j, (e k,e k) = (e j,e j) := ⟨k,rfl⟩
  have h : hd.choose = k := (e.injective (congrArg Prod.fst hd.choose_spec)).symm
  simp only [familyMatrix, le_refl, dite_true, dite_eq_left hd, h]

theorem familyFree {m n : ℕ} (e : Fin n ↪ Fin m)
    (p : GL2 n × (Free e → V2 n)) (k : Free e) :
    familyMatrix e p k.1.1.1 k.1.1.2 = p.2 k := by
  classical
  unfold familyMatrix
  rw [dite_eq_left k.1.2, dite_eq_right k.2]
  congr 1

theorem familyLower {m n : ℕ} (e : Fin n ↪ Fin m)
    (p : GL2 n × (Free e → V2 n)) (i j : Fin m) (h : j < i) :
    familyMatrix e p i j = 0 := by
  classical
  unfold familyMatrix
  rw [dite_eq_right (not_le_of_gt h)]

theorem familySpan {m n : ℕ} (e : Fin n ↪ Fin m) (p : GL2 n × (Free e → V2 n)) :
    Subgroup.closure (Set.range fun v => Multiplicative.ofAdd (matrixB (familyMatrix e p) v v)) = ⊤ := by
  let K := Subgroup.closure (Set.range fun v => Multiplicative.ofAdd (matrixB (familyMatrix e p) v v))
  let P : Submodule (ZMod 2) (V2 n) := AddSubgroup.toZModSubmodule 2 K.toAddSubgroup
  let b := (Pi.basisFun (ZMod 2) (Fin n)).map p.1
  have hP : Submodule.span (ZMod 2) (Set.range b) ≤ P := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k,rfl⟩
    change Multiplicative.ofAdd (p.1 ((Pi.basisFun (ZMod 2) (Fin n)) k)) ∈ K
    rw [Pi.basisFun_apply, ← familyDiag e p k, ← matrix_basis (familyMatrix e p) (e k) (e k)]
    exact Subgroup.subset_closure ⟨Pi.single (e k) 1,rfl⟩
  rw [b.span_eq] at hP
  apply top_unique
  intro w _
  exact hP (show w.toAdd ∈ (⊤ : Submodule (ZMod 2) (V2 n)) from Submodule.mem_top)

theorem familyUnique {m n : ℕ} (e : Fin n ↪ Fin m) :
    Function.Injective (fun (p : GL2 n × (Free e → V2 n)) v => matrixB (familyMatrix e p) v v) := by
  intro p q h
  have hm := triangular_unique (familyLower e p) (familyLower e q) (congrFun h)
  apply Prod.ext
  · let b := Pi.basisFun (ZMod 2) (Fin n)
    change p.1 = q.1
    apply LinearEquiv.toLinearMap_injective
    apply b.ext
    intro i
    change p.1 (b i) = q.1 (b i)
    rw [Pi.basisFun_apply, ← familyDiag e p i, ← familyDiag e q i, hm]
  · funext j
    rw [← familyFree e p j, ← familyFree e q j, hm]


noncomputable def familyTypes {m n : ℕ} (e : Fin n ↪ Fin m) :=
  Quotient (extIsoSetoid (fun p : GL2 n × (Free e → V2 n) => matrixC (familyMatrix e p)))

theorem coord_card (n : ℕ) : Nat.card (V2 n) = 2 ^ n := by
  rw [Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card (α := ZMod 2), ZMod.card]

theorem familyType_lower {m n : ℕ} (e : Fin n ↪ Fin m) :
    2 ^ (n * Nat.card (Free e)) ≤ Nat.card (familyTypes e) * Nat.card (GL2 m) := by
  classical
  let : Finite (GL2 n) := Finite.of_injective (fun z : GL2 n => (z : V2 n → V2 n))
    (fun _ _ h => LinearEquiv.ext fun a => congrFun h a)
  have h := coefficient_orbit_bound m n
    (fun p : GL2 n × (Free e → V2 n) => matrixC (familyMatrix e p))
    (familySpan e) (familyUnique e)
  change Nat.card (GL2 n × (Free e → V2 n)) ≤
    Nat.card (familyTypes e) * (Nat.card (GL2 m) * Nat.card (GL2 n)) at h
  rw [Nat.card_prod, Nat.card_fun, coord_card, ← pow_mul, mul_comm (Nat.card (GL2 n)),
    ← mul_assoc] at h
  let : Nonempty (GL2 n) := ⟨LinearEquiv.refl _ _⟩
  exact Nat.le_of_mul_le_mul_right h Nat.card_pos

theorem card_free {m n : ℕ} (e : Fin n ↪ Fin m) :
    Nat.card (Free e) = Nat.card (Upper m) - n := by
  classical
  let h : Fin n → Upper m := fun k => ⟨(e k,e k),le_rfl⟩
  have hinj : Function.Injective h :=
    fun _ _ eq => e.injective (congrArg (fun z : Upper m => z.1.1) eq)
  have hcard : Nat.card {z : Upper m // ∃ k, z.1 = (e k,e k)} = n := by
    refine (Nat.card_congr (Equiv.ofBijective (fun k : Fin n =>
      (⟨h k,⟨k,rfl⟩⟩ : {z : Upper m // ∃ k, z.1 = (e k,e k)})) ⟨
      fun _ _ eq => hinj (congrArg Subtype.val eq),
      fun z => by
        obtain ⟨k,hk⟩ := z.2
        exact ⟨k,Subtype.ext (Subtype.ext hk.symm)⟩⟩)).symm.trans (Nat.card_fin n)
  rw [Nat.card_eq_fintype_card] at hcard
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card (α := Upper m)]
  exact (Fintype.card_subtype_compl (fun z : Upper m => ∃ k, z.1 = (e k,e k))).trans
    (by rw [hcard])


theorem card_upper (m : ℕ) : Nat.card (Upper m) = m * (m+1) / 2 := by
  classical
  let e : Upper m ≃ (Σ j : Fin m, Fin (j.val+1)) :=
    { toFun := fun z => ⟨z.1.2, ⟨z.1.1.val, by omega⟩⟩
      invFun := fun z => ⟨(⟨z.2.val, by have := z.1.isLt; have := z.2.isLt; omega⟩, z.1),
        by exact Nat.le_of_lt_succ z.2.isLt⟩
      left_inv := by
        rintro ⟨⟨i,j⟩,h⟩
        rfl
      right_inv := by
        rintro ⟨j,k⟩
        rfl }
  rw [Nat.card_congr e, Nat.card_sigma]
  simp only [Nat.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => i+1) m]
  have h : ∑ i ∈ Finset.range m, (i+1) =
      ∑ i ∈ Finset.range (m+1), i := by
    rw [Finset.sum_range_succ']
    simp
  rw [h, Finset.sum_range_id, Nat.add_sub_cancel, Nat.mul_comm]

theorem card_gl_le (m : ℕ) : Nat.card (GL2 m) ≤ 2 ^ (m*m) := by
  classical
  let b := Pi.basisFun (ZMod 2) (Fin m)
  have h := Nat.card_le_card_of_injective (fun g : GL2 m => fun i => g (b i)) (by
    intro x y he
    apply LinearEquiv.toLinearMap_injective
    apply b.ext
    intro i
    exact congrFun he i)
  rwa [Nat.card_fun, coord_card, Nat.card_fin, ← pow_mul] at h

theorem higman_constructive_lower {m n : ℕ} (e : Fin n ↪ Fin m) :
    2 ^ (n * (m*(m+1)/2-n)) ≤ Nat.card (familyTypes e) * 2 ^ (m*m) := by
  have h := (familyType_lower e).trans (Nat.mul_le_mul_left _ (card_gl_le m))
  rwa [card_free, card_upper] at h


noncomputable def familyRep {m n : ℕ} (e : Fin n ↪ Fin m) (q : familyTypes e) :
    GL2 n × (Free e → V2 n) := (Quotient.mk_surjective (s :=
      extIsoSetoid (fun p : GL2 n × (Free e → V2 n) => matrixC (familyMatrix e p)))).hasRightInverse.choose q

theorem familyRep_mk {m n : ℕ} (e : Fin n ↪ Fin m) (q : familyTypes e) :
    (Quotient.mk _ (familyRep e q) : familyTypes e) = q :=
  Quotient.mk_surjective.hasRightInverse.choose_spec q

abbrev familyGroup {m n : ℕ} (e : Fin n ↪ Fin m) (q : familyTypes e) :=
  Ext (matrixC (familyMatrix e (familyRep e q)))

theorem familyGroup_order {m n : ℕ} (e : Fin n ↪ Fin m) (q : familyTypes e) :
    Nat.card (familyGroup e q) = 2^(m+n) := by
  rw [card_ext, coord_card, coord_card, pow_add]

theorem familyGroup_pairwise {m n : ℕ} (e : Fin n ↪ Fin m) {q r : familyTypes e}
    (iso : familyGroup e q ≃* familyGroup e r) : q = r := by
  rw [← familyRep_mk e q, ← familyRep_mk e r]
  exact Quotient.sound ⟨iso⟩

theorem higman_exp_lower {m n : ℕ} (e : Fin n ↪ Fin m) :
    2 ^ (n * (m*(m+1)/2-n) - m*m) ≤ Nat.card (familyTypes e) := by
  let E := n * (m*(m+1)/2-n)
  have h := higman_constructive_lower e
  change 2^E ≤ Nat.card (familyTypes e) * 2^(m*m) at h
  change 2^(E-m*m) ≤ _
  by_cases he : m*m ≤ E
  · apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 2^(m*m))
    rw [← pow_add, Nat.sub_add_cancel he]
    exact h
  · have hpos : 0 < Nat.card (familyTypes e) := by
      by_contra! hzero
      have hz : Nat.card (familyTypes e) = 0 := by omega
      rw [hz,zero_mul] at h
      exact (not_le_of_gt (by positivity : 0 < 2^E)) h
    rw [Nat.sub_eq_zero_of_le (by omega : E ≤ m*m), pow_zero]
    omega

end Higman
