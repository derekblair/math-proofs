import Std

namespace MinimalFacet

-- All arithmetic is exact; no external decision procedure.
theorem wedge_odds (L K A B f g : Nat) (hL : 0 < L)
    (alo : K*f ≤ 2*L*A) (ahi : L*A ≤ K*f)
    (blo : K*g ≤ 2*L*B) (bhi : L*B ≤ K*g) :
    B*f ≤ 2*A*g ∧ A*g ≤ 2*B*f := by
  constructor
  · apply Nat.le_of_mul_le_mul_left _ hL
    calc
      L*(B*f) = (L*B)*f := by ac_rfl
      _ ≤ (K*g)*f := Nat.mul_le_mul_right f bhi
      _ = (K*f)*g := by ac_rfl
      _ ≤ (2*L*A)*g := Nat.mul_le_mul_right g alo
      _ = L*(2*A*g) := by ac_rfl
  · apply Nat.le_of_mul_le_mul_left _ hL
    calc
      L*(A*g) = (L*A)*g := by ac_rfl
      _ ≤ (K*f)*g := Nat.mul_le_mul_right g ahi
      _ = (K*g)*f := by ac_rfl
      _ ≤ (2*L*B)*f := Nat.mul_le_mul_right f blo
      _ = L*(2*B*f) := by ac_rfl

theorem better_first (A B f g : Nat) (hg : 0 < g) (hfg : g ≤ f)
    (h : B*f ≤ 2*A*g) : A+B ≤ 3*A := by
  have h1 := Nat.mul_le_mul_left B hfg
  have h2 : B*g ≤ (2*A)*g := Nat.le_trans h1 h
  have h3 := Nat.le_of_mul_le_mul_right h2 hg
  omega

theorem same_first (A B f : Nat) (hf : 0 < f)
    (h : B*f ≤ 2*A*f ∧ A*f ≤ 2*B*f) :
    A+B ≤ 3*A ∧ A+B ≤ 3*B := by
  exact ⟨better_first A B f f hf (Nat.le_refl _) h.1,
    by have q := better_first B A f f hf (Nat.le_refl _) h.2; omega⟩

variable {V : Type} (R : V → V → Prop)

def lo (x y : V → Nat) (i : V) := min (x i) (y i)
def hi (x y : V → Nat) (i : V) := max (x i) (y i)

inductive Connected (l h : V → Nat) : V → V → Prop
  | refl (i) : Connected l h i i
  | edge {i j} : R i j → l j < h i → Connected l h i j
  | symm {i j} : Connected l h i j → Connected l h j i
  | trans {i j k} : Connected l h i j → Connected l h j k → Connected l h i k

def Mono (x : V → Nat) := ∀ i j, R i j → x i ≤ x j

theorem edge_orientation {x y : V → Nat} (hx : Mono R x) (hy : Mono R y)
    {i j} (hij : R i j) (hc : lo x y j < hi x y i) :
    (x i < y i ↔ x j < y j) := by
  have h1 := hx i j hij
  have h2 := hy i j hij
  unfold lo hi at hc
  omega

theorem connected_orientation {x y : V → Nat} (hx : Mono R x) (hy : Mono R y)
    {i j} (h : Connected R (lo x y) (hi x y) i j) :
    (x i < y i ↔ x j < y j) := by
  induction h with
  | refl _ => rfl
  | edge hij hc => exact edge_orientation R hx hy hij hc
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

noncomputable def left (x y : V → Nat) (flag : V → Prop) (i : V) : Nat :=
  @ite Nat (flag i) (Classical.propDecidable _) (y i) (x i)
noncomputable def right (x y : V → Nat) (flag : V → Prop) (i : V) : Nat :=
  @ite Nat (flag i) (Classical.propDecidable _) (x i) (y i)

theorem swap_lo (x y : V → Nat) (flag : V → Prop) :
    lo (left x y flag) (right x y flag) = lo x y := by
  classical
  funext i
  by_cases h : flag i <;> simp [lo,left,right,h,Nat.min_comm]

theorem swap_hi (x y : V → Nat) (flag : V → Prop) :
    hi (left x y flag) (right x y flag) = hi x y := by
  classical
  funext i
  by_cases h : flag i <;> simp [hi,left,right,h,Nat.max_comm]

theorem swap_twice (x y : V → Nat) (flag : V → Prop) :
    left (left x y flag) (right x y flag) flag = x ∧
    right (left x y flag) (right x y flag) flag = y := by
  classical
  constructor <;> funext i <;> by_cases h : flag i <;> simp [left,right,h]

theorem swap_mono {x y : V → Nat} (hx : Mono R x) (hy : Mono R y)
    (flag : V → Prop)
    (hf : ∀ i j, Connected R (lo x y) (hi x y) i j → (flag i ↔ flag j)) :
    Mono R (left x y flag) ∧ Mono R (right x y flag) := by
  classical
  constructor <;> intro i j hij <;>
    have h1 := hx i j hij <;> have h2 := hy i j hij <;>
    by_cases a : flag i <;> by_cases b : flag j <;>
    simp [left,right,a,b]
  all_goals try assumption
  all_goals
    apply Nat.le_of_not_gt
    intro h
    have hc : lo x y j < hi x y i := by unfold lo hi; omega
    have he := hf i j (Connected.edge hij hc)
    first | exact b (he.mp a) | exact a (he.mpr b)

def highFlag (x y b : V → Nat) (i : V) : Prop :=
  ∃ j, Connected R (lo x y) (hi x y) i j ∧ lo x y j < b j

def lowFlag (x y d : V → Nat) (i : V) : Prop :=
  ∃ j, Connected R (lo x y) (hi x y) i j ∧ d j < hi x y j

theorem highFlag_const {x y b : V → Nat} {i j}
    (h : Connected R (lo x y) (hi x y) i j) :
    highFlag R x y b i ↔ highFlag R x y b j := by
  constructor
  · rintro ⟨k,hk,tail⟩
    exact ⟨k,Connected.trans (Connected.symm h) hk,tail⟩
  · rintro ⟨k,hk,tail⟩
    exact ⟨k,Connected.trans h hk,tail⟩

theorem lowFlag_const {x y d : V → Nat} {i j}
    (h : Connected R (lo x y) (hi x y) i j) :
    lowFlag R x y d i ↔ lowFlag R x y d j := by
  constructor
  · rintro ⟨k,hk,tail⟩
    exact ⟨k,Connected.trans (Connected.symm h) hk,tail⟩
  · rintro ⟨k,hk,tail⟩
    exact ⟨k,Connected.trans h hk,tail⟩

theorem positive_box {x y a b : V → Nat} (hx : Mono R x) (hy : Mono R y)
    (ha : ∀ i, a i ≤ x i) (hb : ∀ i, b i ≤ y i) :
    (∀ i, a i ≤ left x y (highFlag R x y b) i) ∧
    (∀ i, b i ≤ left x y (highFlag R x y b) i) := by
  classical
  constructor
  · intro i
    by_cases f : highFlag R x y b i
    · simp [left,f]
      apply Nat.le_of_not_gt
      intro hn
      rcases f with ⟨j,hj,hlo⟩
      have hA := ha i
      have hB := hb j
      have eq := connected_orientation R hx hy hj
      unfold lo at hlo
      omega
    · simpa [left,f] using ha i
  · intro i
    by_cases f : highFlag R x y b i
    · simpa [left,f] using hb i
    · simp [left,f]
      apply Nat.le_of_not_gt
      intro hn
      have hB := hb i
      apply f
      refine ⟨i,Connected.refl i,?_⟩
      unfold lo
      omega

theorem negative_box {x y a d : V → Nat} (hx : Mono R x) (hy : Mono R y)
    (ha : ∀ i, a i ≤ x i) (hd : ∀ i, x i ≤ d i) :
    (∀ i, a i ≤ left x y (lowFlag R x y d) i) ∧
    (∀ i, right x y (lowFlag R x y d) i ≤ d i) := by
  classical
  constructor
  · intro i
    by_cases f : lowFlag R x y d i
    · simp [left,f]
      apply Nat.le_of_not_gt
      intro hn
      rcases f with ⟨j,hj,hhi⟩
      have hA := ha i
      have hD := hd j
      have eq := connected_orientation R hx hy hj
      unfold hi at hhi
      omega
    · simpa [left,f] using ha i
  · intro i
    by_cases f : lowFlag R x y d i
    · simpa [right,f] using hd i
    · simp [right,f]
      apply Nat.le_of_not_gt
      intro hn
      have hD := hd i
      apply f
      refine ⟨i,Connected.refl i,?_⟩
      unfold hi
      omega

theorem highFlag_stable (x y b : V → Nat) :
    let flag := highFlag R x y b
    highFlag R (left x y flag) (right x y flag) b = flag := by
  dsimp
  unfold highFlag
  rw [swap_lo,swap_hi]

theorem lowFlag_stable (x y d : V → Nat) :
    let flag := lowFlag R x y d
    lowFlag R (left x y flag) (right x y flag) d = flag := by
  dsimp
  unfold lowFlag
  rw [swap_lo,swap_hi]

theorem positive_involution (x y b : V → Nat) :
    let f := highFlag R x y b
    let p := left x y f
    let q := right x y f
    left p q (highFlag R p q b) = x ∧ right p q (highFlag R p q b) = y := by
  dsimp only
  rw [highFlag_stable]
  exact swap_twice x y _

theorem negative_involution (x y d : V → Nat) :
    let f := lowFlag R x y d
    let p := left x y f
    let q := right x y f
    left p q (lowFlag R p q d) = x ∧ right p q (lowFlag R p q d) = y := by
  dsimp only
  rw [lowFlag_stable]
  exact swap_twice x y _

def Feasible (l u x : V → Nat) : Prop :=
  Mono R x ∧ ∀ i, l i ≤ x i ∧ x i ≤ u i

theorem swap_feasible {l u x y : V → Nat}
    (hx : Feasible R l u x) (hy : Feasible R l u y) (flag : V → Prop)
    (hf : ∀ i j, Connected R (lo x y) (hi x y) i j → (flag i ↔ flag j)) :
    Feasible R l u (left x y flag) ∧ Feasible R l u (right x y flag) := by
  classical
  have h := swap_mono R hx.1 hy.1 flag hf
  constructor <;> constructor
  · exact h.1
  · intro i
    by_cases f : flag i
    · simpa [left,f] using hy.2 i
    · simpa [left,f] using hx.2 i
  · exact h.2
  · intro i
    by_cases f : flag i
    · simpa [right,f] using hx.2 i
    · simpa [right,f] using hy.2 i

noncomputable def posPair (b : V → Nat) (p : (V → Nat) × (V → Nat)) :
    (V → Nat) × (V → Nat) :=
  (left p.1 p.2 (highFlag R p.1 p.2 b), right p.1 p.2 (highFlag R p.1 p.2 b))

noncomputable def negPair (d : V → Nat) (p : (V → Nat) × (V → Nat)) :
    (V → Nat) × (V → Nat) :=
  (left p.1 p.2 (lowFlag R p.1 p.2 d), right p.1 p.2 (lowFlag R p.1 p.2 d))

theorem posPair_injective (b : V → Nat) : Function.Injective (posPair R b) := by
  intro p q he
  have h1 : posPair R b (posPair R b p) = p := Prod.ext (positive_involution R p.1 p.2 b).1 (positive_involution R p.1 p.2 b).2
  have h2 : posPair R b (posPair R b q) = q := Prod.ext (positive_involution R q.1 q.2 b).1 (positive_involution R q.1 q.2 b).2
  rw [←h1,←h2,he]

theorem negPair_injective (d : V → Nat) : Function.Injective (negPair R d) := by
  intro p q he
  have h1 : negPair R d (negPair R d p) = p := Prod.ext (negative_involution R p.1 p.2 d).1 (negative_involution R p.1 p.2 d).2
  have h2 : negPair R d (negPair R d q) = q := Prod.ext (negative_involution R q.1 q.2 d).1 (negative_involution R q.1 q.2 d).2
  rw [←h1,←h2,he]

theorem positive_map {l u a b : V → Nat} {p : (V → Nat) × (V → Nat)}
    (hx : Feasible R l u p.1) (hy : Feasible R l u p.2)
    (ha : ∀ i, a i ≤ p.1 i) (hb : ∀ i, b i ≤ p.2 i) :
    Feasible R l u (posPair R b p).1 ∧ Feasible R l u (posPair R b p).2 ∧
    (∀ i, a i ≤ (posPair R b p).1 i) ∧ (∀ i, b i ≤ (posPair R b p).1 i) := by
  have hh := swap_feasible R hx hy (highFlag R p.1 p.2 b)
    (fun _ _ h => highFlag_const R h)
  have h := positive_box R hx.1 hy.1 ha hb
  exact ⟨hh.1, hh.2, h.1, h.2⟩

theorem negative_map {l u a d : V → Nat} {p : (V → Nat) × (V → Nat)}
    (hx : Feasible R l u p.1) (hy : Feasible R l u p.2)
    (ha : ∀ i, a i ≤ p.1 i) (hd : ∀ i, p.1 i ≤ d i) :
    Feasible R l u (negPair R d p).1 ∧ Feasible R l u (negPair R d p).2 ∧
    (∀ i, a i ≤ (negPair R d p).1 i) ∧ (∀ i, (negPair R d p).2 i ≤ d i) := by
  have hh := swap_feasible R hx hy (lowFlag R p.1 p.2 d)
    (fun _ _ h => lowFlag_const R h)
  have h := negative_box R hx.1 hy.1 ha hd
  exact ⟨hh.1,hh.2,h.1,h.2⟩

-- An actual finite cardinality consequence for any complete enumerations.
theorem inj_list_length {α β : Type} (f : α → β) (hf : Function.Injective f)
    (xs : List α) (ys : List β) (hn : xs.Nodup)
    (hm : ∀ x ∈ xs, f x ∈ ys) : xs.length ≤ ys.length := by
  classical
  induction xs generalizing ys with
  | nil => simp
  | cons a tail ih =>
    have ht := List.nodup_cons.mp hn
    have ha : f a ∈ ys := hm a (by simp)
    have hre : ∀ x ∈ tail, f x ∈ ys.erase (f a) := by
      intro x hx
      apply (List.mem_erase_of_ne (by
        intro eq
        have he := hf eq
        subst x
        exact ht.1 hx)).mpr
      exact hm x (by simp [hx])
    have h := ih (ys.erase (f a)) ht.2 hre
    rw [List.length_erase, if_pos ha] at h
    have hp : 0 < ys.length := List.length_pos_of_mem ha
    simp only [List.length_cons]
    omega

def cart {α β : Type} (xs : List α) (ys : List β) : List (α × β) :=
  xs.flatMap (fun x => ys.map (fun y => (x,y)))

theorem mem_cart {α β : Type} {xs : List α} {ys : List β} {x : α} {y : β} :
    (x,y) ∈ cart xs ys ↔ x ∈ xs ∧ y ∈ ys := by
  simp [cart,List.mem_flatMap,List.mem_map]

theorem length_cart {α β : Type} (xs : List α) (ys : List β) :
    (cart xs ys).length = xs.length * ys.length := by
  induction xs with
  | nil => simp [cart]
  | cons a t ih =>
    simp only [cart,List.flatMap_cons,List.length_append,List.length_map,List.length_cons]
    change ys.length + (cart t ys).length = (t.length+1)*ys.length
    rw [ih,Nat.add_mul]
    omega

theorem nodup_cart {α β : Type} {xs : List α} {ys : List β}
    (hx : xs.Nodup) (hy : ys.Nodup) : (cart xs ys).Nodup := by
  induction xs with
  | nil => simp [cart]
  | cons a t ih =>
    have ht := List.nodup_cons.mp hx
    change ((ys.map (fun y => (a,y))) ++ cart t ys).Nodup
    apply List.nodup_append.mpr
    refine ⟨?_,ih ht.2,?_⟩
    · exact List.Pairwise.map _ (fun b c h e => h (congrArg Prod.snd e)) hy
    · rintro p hp q hq rfl
      rcases List.mem_map.mp hp with ⟨b,hb,rfl⟩
      exact ht.1 (mem_cart.mp hq).1

-- All lists here enumerate exactly the indicated subsets of a finite feasible grid.
theorem positive_cardinality (l u a b : V → Nat)
    (G A B AB : List (V → Nat))
    (hG : ∀ x, x ∈ G ↔ Feasible R l u x)
    (hA : ∀ x, x ∈ A ↔ Feasible R l u x ∧ ∀ i, a i ≤ x i)
    (hB : ∀ x, x ∈ B ↔ Feasible R l u x ∧ ∀ i, b i ≤ x i)
    (hAB : ∀ x, x ∈ AB ↔ Feasible R l u x ∧ (∀ i, a i ≤ x i) ∧ (∀ i, b i ≤ x i))
    (na : A.Nodup) (nb : B.Nodup) :
    A.length * B.length ≤ AB.length * G.length := by
  have h : (cart A B).length ≤ (cart AB G).length :=
    inj_list_length (posPair R b) (posPair_injective R b) _ _ (nodup_cart na nb) (by
      rintro ⟨x,y⟩ hm
      have H := mem_cart.mp hm
      have X := (hA x).mp H.1
      have Y := (hB y).mp H.2
      have Q := positive_map R (p := (x,y)) X.1 Y.1 X.2 Y.2
      exact mem_cart.mpr ⟨(hAB _).mpr ⟨Q.1,Q.2.2.1,Q.2.2.2⟩,(hG _).mpr Q.2.1⟩)
  simpa [length_cart] using h

theorem negative_cardinality (l u a d : V → Nat)
    (G A D AD : List (V → Nat))
    (hG : ∀ x, x ∈ G ↔ Feasible R l u x)
    (hA : ∀ x, x ∈ A ↔ Feasible R l u x ∧ ∀ i, a i ≤ x i)
    (hD : ∀ x, x ∈ D ↔ Feasible R l u x ∧ ∀ i, x i ≤ d i)
    (hAD : ∀ x, x ∈ AD ↔ Feasible R l u x ∧ (∀ i, a i ≤ x i) ∧ (∀ i, x i ≤ d i))
    (nad : AD.Nodup) (ng : G.Nodup) :
    AD.length * G.length ≤ A.length * D.length := by
  have h : (cart AD G).length ≤ (cart A D).length :=
    inj_list_length (negPair R d) (negPair_injective R d) _ _ (nodup_cart nad ng) (by
      rintro ⟨x,y⟩ hm
      have H := mem_cart.mp hm
      have X := (hAD x).mp H.1
      have Y := (hG y).mp H.2
      have Q := negative_map R (p := (x,y)) X.1 Y X.2.1 X.2.2
      exact mem_cart.mpr ⟨(hA _).mpr ⟨Q.1,Q.2.2.1⟩,(hD _).mpr ⟨Q.2.1,Q.2.2.2⟩⟩)
  simpa [length_cart] using h

def sumBy {α : Type} (xs : List α) (f : α → Nat) : Nat :=
  (xs.map f).sum

theorem sum_mono {α : Type} (xs : List α) (f g : α → Nat)
    (h : ∀ x ∈ xs, f x ≤ g x) : sumBy xs f ≤ sumBy xs g := by
  induction xs with
  | nil => simp [sumBy]
  | cons x t ih =>
    have hh := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    simp only [sumBy,List.map_cons,List.sum_cons] at *
    omega

theorem sum_add {α : Type} (xs : List α) (f g : α → Nat) :
    sumBy xs (fun x => f x + g x) = sumBy xs f + sumBy xs g := by
  induction xs with
  | nil => simp [sumBy]
  | cons x t ih =>
    change f x + g x + sumBy t (fun y => f y + g y) =
      (f x + sumBy t f) + (g x + sumBy t g)
    rw [ih]
    omega

theorem sum_mul {α : Type} (xs : List α) (f : α → Nat) (k : Nat) :
    sumBy xs (fun x => k*f x) = k*sumBy xs f := by
  induction xs with
  | nil => simp [sumBy]
  | cons x t ih =>
    change k*f x + sumBy t (fun x => k*f x) = k*(f x + sumBy t f)
    rw [ih,Nat.mul_add]

theorem sum_mul_right {α : Type} (xs : List α) (f : α → Nat) (k : Nat) :
    sumBy xs (fun x => f x*k) = sumBy xs f*k := by
  simp only [Nat.mul_comm _ k]
  exact sum_mul xs f k

theorem sum_exchange {α β : Type} (xs : List α) (ys : List β) (f : α → β → Nat) :
    sumBy xs (fun x => sumBy ys (f x)) = sumBy ys (fun y => sumBy xs (fun x => f x y)) := by
  induction xs with
  | nil =>
    change 0 = sumBy ys (fun _ => 0)
    induction ys with
    | nil => rfl
    | cons a t ih => simpa [sumBy] using ih
  | cons a t ih =>
    change sumBy ys (f a) + sumBy t (fun x => sumBy ys (f x)) =
      sumBy ys (fun y => f a y + sumBy t (fun x => f x y))
    rw [sum_add,ih]

theorem sum_rectangle {α β : Type} (xs : List α) (ys : List β)
    (f : α → Nat) (g : β → Nat) :
    sumBy xs (fun x => sumBy ys (fun y => f x*g y)) = sumBy xs f * sumBy ys g := by
  have h : (fun x => sumBy ys (fun y => f x*g y)) = (fun x => f x * sumBy ys g) :=
    funext (fun x => sum_mul ys g (f x))
  rw [h,sum_mul_right]

-- Pointwise negative correlations sum to the wedge upper bound.
theorem grid_upper {α β : Type} (xs : List α) (ys : List β)
    (D : Nat) (G : α → β → Nat) (F : α → Nat) (H : β → Nat)
    (hc : ∀ x ∈ xs, ∀ y ∈ ys, D*G x y ≤ F x*H y) :
    D * sumBy xs (fun x => sumBy ys (G x)) ≤ sumBy xs F * sumBy ys H := by
  rw [←sum_mul,←sum_rectangle]
  apply sum_mono
  intro x hx
  rw [←sum_mul]
  exact sum_mono ys _ _ (hc x hx)

-- Positive threshold correlations integrated over two finite ranges.
theorem grid_product_lower {α β γ : Type} (xs : List α) (ys : List β) (zs : List γ)
    (b : γ → α → Nat) (m : γ → β → Nat)
    (hc : ∀ x ∈ xs, ∀ y ∈ ys,
      sumBy zs (fun z => b z x) * sumBy zs (fun z => m z y) ≤
      zs.length * sumBy zs (fun z => b z x*m z y)) :
    sumBy zs (fun z => sumBy xs (b z)) * sumBy zs (fun z => sumBy ys (m z)) ≤
    zs.length * sumBy zs (fun z => sumBy xs (b z)*sumBy ys (m z)) := by
  let D := zs.length
  have h : sumBy xs (fun x => sumBy ys (fun y =>
      sumBy zs (fun z => b z x)*sumBy zs (fun z => m z y))) ≤
      sumBy xs (fun x => sumBy ys (fun y => D*sumBy zs (fun z => b z x*m z y))) :=
    sum_mono xs _ _ (fun x hx => sum_mono ys _ _ (hc x hx))
  rw [sum_rectangle,←sum_exchange zs xs b,←sum_exchange zs ys m] at h
  have he : (fun x => sumBy ys (fun y => D*sumBy zs (fun z => b z x*m z y))) =
      (fun x => D * sumBy ys (fun y => sumBy zs (fun z => b z x*m z y))) :=
    funext (fun x => sum_mul ys _ D)
  rw [he,sum_mul] at h
  have hswap : sumBy xs (fun x => sumBy ys (fun y => sumBy zs (fun z => b z x*m z y))) =
      sumBy zs (fun z => sumBy xs (b z)*sumBy ys (m z)) := by
    have h1 : (fun x => sumBy ys (fun y => sumBy zs (fun z => b z x*m z y))) =
        (fun x => sumBy zs (fun z => sumBy ys (fun y => b z x*m z y))) :=
      funext (fun x => sum_exchange ys zs _)
    rw [h1,sum_exchange xs zs]
    exact congrArg (sumBy zs) (funext (fun z => sum_rectangle xs ys (b z) (m z)))
  rw [hswap] at h
  exact h

theorem grid_area_lower {γ : Type} (zs : List γ) (b m w : γ → Nat)
    (hc : sumBy zs b * sumBy zs m ≤ zs.length * sumBy zs (fun z => b z*m z))
    (hw : ∀ z ∈ zs, b z*m z ≤ 2*w z) :
    sumBy zs b * sumBy zs m ≤ 2*zs.length*sumBy zs w := by
  have h := sum_mono zs _ _ hw
  rw [sum_mul] at h
  calc
    _ ≤ zs.length * sumBy zs (fun z => b z*m z) := hc
    _ ≤ zs.length * (2 * sumBy zs w) := Nat.mul_le_mul_left _ h
    _ = _ := by ac_rfl

-- Elementary pointwise triangle-area bound in integer units.
theorem triangle_area (b m w : Nat) (hm : m ≤ b)
    (identity : 2*w + m*(m-1) = 2*b*m) : b*m ≤ 2*w := by
  have h0 : m-1 ≤ b := by omega
  have h1 := Nat.mul_le_mul_left m h0
  have h2 : m*(m-1) ≤ b*m := by simpa [Nat.mul_comm] using h1
  have h3 : 2*b*m=b*m+b*m := by rw [Nat.mul_assoc, Nat.two_mul]
  omega

-- Leading coefficient cannot be obscured by a uniformly lower-degree error.
theorem leading_coefficient (C D E k : Nat)
    (h : ∀ q : Nat, C*q^(k+1) ≤ D*q^(k+1)+E*q^k) : C ≤ D := by
  let q := E+1
  have hq : 0 < q := by dsimp [q]; omega
  have hpow : 0 < q^k := Nat.pow_pos hq
  have H := h q
  rw [Nat.pow_succ] at H
  have HE : C*q^k*q ≤ (D*q+E)*q^k := by
    rw [Nat.add_mul]
    simpa only [Nat.mul_assoc,Nat.mul_comm q (q^k)] using H
  have HF : (C*q)*q^k ≤ (D*q+E)*q^k := by
    simpa only [Nat.mul_assoc,Nat.mul_comm q (q^k)] using HE
  have HG := Nat.le_of_mul_le_mul_right HF hpow
  by_cases hc : C ≤ D
  · exact hc
  · have hh : D+1 ≤ C := by omega
    have ht := Nat.mul_le_mul_right q hh
    rw [Nat.add_mul,Nat.one_mul] at ht
    dsimp [q] at *
    omega

-- Compare the same upward event after lower versus upper truncation of a box.
theorem shifted_box (C D E F G H : Nat) (hC : 0 < C)
    (down : C*G ≤ E*F) (up : E*D ≤ C*H) :
    D*G ≤ F*H := by
  apply Nat.le_of_mul_le_mul_left _ hC
  calc
    C*(D*G) = (C*G)*D := by ac_rfl
    _ ≤ (E*F)*D := Nat.mul_le_mul_right D down
    _ = (E*D)*F := by ac_rfl
    _ ≤ (C*H)*F := Nat.mul_le_mul_right F up
    _ = C*(F*H) := by ac_rfl

-- Literal finite obstruction: not every balanced deletion witness survives.
def perms : Nat → List Nat → List (List Nat)
  | 0, _ => [[]]
  | k+1, xs => xs.flatMap (fun x => (perms k (xs.erase x)).map (fun t => x::t))

def literalOrders (xs : List Nat) (edges : List (Nat × Nat)) : List (List Nat) :=
  (perms xs.length xs).filter (fun L => edges.all (fun p => L.idxOf p.1 < L.idxOf p.2))

def beforeCount (Ls : List (List Nat)) (x y : Nat) : Nat :=
  (Ls.filter (fun L => L.idxOf x < L.idxOf y)).length

def earlyCount (Ls : List (List Nat)) (x : Nat) : Nat :=
  (Ls.filter (fun L => L.head? == some x)).length

def fiveFull := literalOrders [0,1,2,3,4] [(0,2),(0,3),(2,3),(0,4)]
def fiveDeleted := literalOrders [1,2,3,4] [(2,3)]

theorem deletion_boundary_fixture :
    fiveFull.length = 15 ∧ fiveDeleted.length = 12 ∧
    earlyCount fiveFull 0 = 12 ∧ earlyCount fiveFull 1 = 3 ∧
    beforeCount fiveFull 0 1 = 12 ∧
    beforeCount fiveDeleted 1 3 = 8 ∧ beforeCount fiveFull 1 3 = 11 := by decide

-- Shuffle enumeration: each component has two orders (swapping its roots).
def interleave : Nat → List Nat → List Nat → List (List Nat)
  | 0, _, _ => [[]]
  | k+1, [], ys => [ys]
  | k+1, xs, [] => [xs]
  | k+1, x::xs, y::ys =>
      (interleave k xs (y::ys)).map (fun t => x::t) ++
      (interleave k (x::xs) ys).map (fun t => y::t)

def armOrders : List (List Nat) := [[1,2,3,4,5],[2,1,3,4,5]]
def otherArmOrders : List (List Nat) := [[6,7,8,9,10],[7,6,8,9,10]]
def elevenFull : List (List Nat) :=
  armOrders.flatMap (fun a => otherArmOrders.flatMap
    (fun b => interleave 11 (0::a) b))
def elevenDeleted : List (List Nat) :=
  armOrders.flatMap (fun a => otherArmOrders.flatMap (fun b => interleave 10 a b))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem exact_half_deletion_fixture :
    elevenFull.length = 1848 ∧ elevenDeleted.length = 1008 ∧
    earlyCount elevenFull 0 = 1008 ∧ earlyCount elevenFull 6 = 420 ∧
    earlyCount elevenFull 7 = 420 ∧
    beforeCount elevenFull 6 0 = 588 ∧ beforeCount elevenFull 7 0 = 588 ∧
    beforeCount elevenDeleted 1 6 = 504 ∧ beforeCount elevenFull 1 6 = 609 := by decide

end MinimalFacet
#print axioms MinimalFacet.wedge_odds
#print axioms MinimalFacet.better_first
#print axioms MinimalFacet.same_first
#print axioms MinimalFacet.swap_mono
#print axioms MinimalFacet.positive_box
#print axioms MinimalFacet.negative_box
#print axioms MinimalFacet.positive_involution
#print axioms MinimalFacet.negative_involution
#print axioms MinimalFacet.positive_map
#print axioms MinimalFacet.negative_map
#print axioms MinimalFacet.posPair_injective
#print axioms MinimalFacet.negPair_injective
#print axioms MinimalFacet.inj_list_length
#print axioms MinimalFacet.positive_cardinality
#print axioms MinimalFacet.negative_cardinality
#print axioms MinimalFacet.grid_upper
#print axioms MinimalFacet.grid_product_lower
#print axioms MinimalFacet.grid_area_lower
#print axioms MinimalFacet.triangle_area
#print axioms MinimalFacet.leading_coefficient
#print axioms MinimalFacet.shifted_box
#print axioms MinimalFacet.deletion_boundary_fixture
#print axioms MinimalFacet.exact_half_deletion_fixture
