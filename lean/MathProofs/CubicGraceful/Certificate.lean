import MathProofs.CubicGraceful.Readback
import MathProofs.CubicGraceful.Census
import MathProofs.CubicGraceful.DegreeBound

/-! Squeeze the populations of connected and disconnected labeled graphs
between disjoint orbit lower bounds and a common upper bound. -/
namespace CubicGraceful.Refine
open SimpleGraph Function

/-- For a disconnected row the code field gives the size of the cut
and the two labeling fields are unused. -/
structure Entry where
  table : ℕ
  code : ℕ
  labels : ℕ
  pairs : ℕ
  instructions : List ℕ
  fingerprint : ℕ
  weight : ℕ

variable {n : ℕ} [NeZero n] {d l m h k w j v : ℕ} {b : Bool}

def verify (n d : ℕ) [NeZero n] (b : Bool) (a : Entry) : Bool :=
  check n a.table &&
  (if b then tree n a.table && readback n a.table a.code a.labels a.pairs
   else separated n a.table a.code) &&
  key n a.table d == a.fingerprint &&
  decide (a.weight * estimate a.table (colors n a.table d) a.instructions ≤ n.factorial)

def Block (n d : ℕ) [NeZero n] (b : Bool) (l h k w : ℕ) : Prop :=
  ∃ rs : List Entry, rs.length = k ∧ (rs.map Entry.weight).sum = w ∧
    rs.Pairwise (fun x y => x.fingerprint < y.fingerprint) ∧
    ∀ x ∈ rs, l ≤ x.fingerprint ∧ x.fingerprint < h ∧ verify n d b x = true

theorem block (rs : List Entry)
    (ok : rs.length = k ∧ (rs.map Entry.weight).sum = w ∧
      rs.Pairwise (fun x y => x.fingerprint < y.fingerprint) ∧
      (rs.all fun x => decide (l ≤ x.fingerprint ∧ x.fingerprint < h) && verify n d b x) = true) :
    Block n d b l h k w := by
  refine ⟨rs,ok.1,ok.2.1,ok.2.2.1,?_⟩
  simpa only [List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq,and_assoc] using ok.2.2.2

theorem combine (a : Block n d b l m k w) (c : Block n d b m h j v)
    (lo : l ≤ m) (hi : m ≤ h) :
    Block n d b l h (k+j) (w+v) := by
  obtain ⟨xs,rfl,rfl,px,hx⟩ := a
  obtain ⟨ys,rfl,rfl,py,hy⟩ := c
  refine ⟨xs ++ ys,List.length_append,by simp, List.pairwise_append.mpr ⟨px,py,?_⟩,?_⟩
  · exact fun x mx y my => lt_of_lt_of_le (hx x mx).2.1 (hy y my).1
  · intro x e
    rcases List.mem_append.mp e with ex | ey
    · have a := hx x ex
      exact ⟨a.1,by omega,a.2.2⟩
    · have a := hy x ey
      exact ⟨by omega,a.2⟩

def component (b : Bool) (G : SimpleGraph (Fin n)) : Prop :=
  if b then G.Connected else ¬G.Connected

abbrev Family (n : ℕ) (b : Bool) :=
  {G : SimpleGraph (Fin n) // component b G ∧ Cubic G}

theorem member {a : Entry} (ok : verify n d b a) :
    component b (graph n a.table) ∧ Cubic (graph n a.table) := by
  simp only [verify,Bool.and_eq_true] at ok
  refine ⟨?_,cubic ok.1.1.1⟩
  cases b with
  | false => exact disconnected ok.1.1.2
  | true =>
    have ht := ok.1.1.2
    simp only [ite_true,Bool.and_eq_true] at ht
    exact connected ok.1.1.1 ht.1

theorem copies_lower {a : Entry} (ok : verify n d b a) :
    a.weight ≤ n.factorial / Nat.card (graph n a.table ≃g graph n a.table) := by
  simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at ok
  have le := (Nat.mul_le_mul_left _ (aut_bound ok.1.1.1 d a.instructions)).trans ok.2
  rw [← copies_mul_aut (graph n a.table)] at le
  rw [← card_copies]
  exact Nat.le_of_mul_le_mul_right le
    (Nat.card_pos_iff.mpr ⟨⟨RelIso.refl _⟩,inferInstance⟩)

omit [NeZero n] in
theorem orbit_le (R : Fin k → Family n b)
    (distinct : ∀ i j, Nonempty ((R i).val ≃g (R j).val) → i = j) :
    (∑ i, n.factorial / Nat.card ((R i).val ≃g (R i).val)) ≤ Nat.card (Family n b) := by
  classical
  have preserve {G H : SimpleGraph (Fin n)} (e : G ≃g H) (hc : component b H) :
      component b G := by
    unfold component
    rw [e.connected_iff]
    exact hc
  let forget : (Σ i, Copies (R i).val) → Family n b := fun ⟨i,H⟩ =>
    let e := Classical.choice H.property
    ⟨H.val,preserve e (R i).property.1,Cubic.of_iso e (R i).property.2⟩
  have inj : Injective forget := by
    rintro ⟨i,⟨H,hi⟩⟩ ⟨j,⟨K,hj⟩⟩ eq
    have hk : H = K := congrArg Subtype.val eq
    subst K
    have ij := distinct i j ⟨(Classical.choice hi).symm.trans (Classical.choice hj)⟩
    subst j
    rfl
  have le := Nat.card_le_card_of_injective forget inj
  rw [Nat.card_sigma] at le
  simpa only [card_copies] using le

theorem population (a : Block n d b l h k w) :
    ∃ R : Fin k → Family n b,
      (b = true → ∀ i, ∃ code, Nonempty ((R i).val ≃g decode (3*n/2) code)) ∧
      (∀ i j, Nonempty ((R i).val ≃g (R j).val) → i = j) ∧
      w ≤ (∑ i, n.factorial / Nat.card ((R i).val ≃g (R i).val)) ∧
      (∑ i, n.factorial / Nat.card ((R i).val ≃g (R i).val)) ≤ Nat.card (Family n b) := by
  obtain ⟨rs,rfl,rfl,pw,hv⟩ := a
  have ok (i : Fin rs.length) : verify n d b (rs.get i) :=
    (hv _ (List.get_mem _ _)).2.2
  let R (i : Fin rs.length) : Family n b := ⟨_,member (ok i)⟩
  have distinct (i j : Fin rs.length) (iso : Nonempty ((R i).val ≃g (R j).val)) : i = j := by
    have good (z : Fin rs.length) :
        check n (rs.get z).table ∧ key n (rs.get z).table d = (rs.get z).fingerprint := by
      have e := ok z
      simp only [verify,Bool.and_eq_true,beq_iff_eq] at e
      exact ⟨e.1.1.1,e.1.2⟩
    obtain ⟨e⟩ := iso
    have eq := (good i).2.symm.trans ((key_iso (good i).1 (good j).1 e d).trans (good j).2)
    rcases lt_trichotomy i.val j.val with lt | he | gt
    · exact ((List.pairwise_iff_getElem.mp pw _ _ i.isLt j.isLt lt).ne eq).elim
    · exact Fin.ext he
    · exact ((List.pairwise_iff_getElem.mp pw _ _ j.isLt i.isLt gt).ne eq.symm).elim
  refine ⟨R,?_,distinct,?_,orbit_le R distinct⟩
  · intro he i
    have e := ok i
    rw [he] at e
    simp only [verify,ite_true,Bool.and_eq_true] at e
    exact ⟨_,iso_of_readback e.1.1.1 e.1.1.2.2⟩
  · rw [← List.ofFn_getElem_eq_map,List.sum_ofFn]
    exact Finset.sum_le_sum (fun i _ => copies_lower (ok i))

theorem both (n : ℕ) : Nat.card (Family n true) + Nat.card (Family n false) ≤
    Nat.card {G : SimpleGraph (Fin n) // Cubic G} := by
  let f : Family n true ⊕ Family n false → {G : SimpleGraph (Fin n) // Cubic G} :=
    Sum.elim (fun x => ⟨x.val,x.property.2⟩) (fun y => ⟨y.val,y.property.2⟩)
  rw [← Nat.card_sum]
  apply Nat.card_le_card_of_injective f
  rintro (x|x) (y|y) eq
  · exact congrArg Sum.inl (Subtype.ext (Subtype.mk.inj eq))
  · have e : x.val = y.val := congrArg Subtype.val eq
    have c : x.val.Connected := x.property.1
    exact False.elim ((show ¬y.val.Connected from y.property.1) (e ▸ c))
  · have e : x.val = y.val := congrArg Subtype.val eq
    have c : y.val.Connected := y.property.1
    exact False.elim ((show ¬x.val.Connected from x.property.1) (e ▸ c))
  · exact congrArg Sum.inr (Subtype.ext (Subtype.mk.inj eq))

/-- Exact counts follow from one upper bound and two lower bounds.
In particular the estimate at each row needs only one-sided soundness. -/
theorem close {l' h' : ℕ} (a : Block n d true l h k w) (c : Block n d false l' h' j v)
    (upper : Nat.card {G : SimpleGraph (Fin n) // Cubic G} ≤ w + v) : Census n k w := by
  obtain ⟨R,code,distinct,lower₁,le₁⟩ := population a
  obtain ⟨_,_,_,lower₂,le₂⟩ := population c
  have total := (both n).trans upper
  refine ⟨R,code rfl,distinct,by omega,?_⟩
  change Nat.card (Family n true) = w
  omega

end CubicGraceful.Refine
