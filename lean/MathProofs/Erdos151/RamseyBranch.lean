import MathProofs.Erdos151.RamseyCapacity

/-! A refutation tree. A missing edge demands a common mark. A binary
split either puts a mark on a vertex or forbids it. Leaves use an
independent eight-set or a missing incidence across two layers. -/
open Finset
namespace Erdos151

variable {M : Fin 34 → ℕ} {S : Slots} {L : Fin 34 → Finset (Fin 6)} {p : Fin 6 ≃ Fin 6}

def maskOf : List (Fin 34) → ℕ
  | [] => 0
  | x :: xs => bitAt x ||| maskOf xs

theorem in_maskOf {x : Fin 34} {I : List (Fin 34)} : InMask x (maskOf I) ↔ x ∈ I := by
  induction I with
  | nil => simp [InMask,maskOf]
  | cons y I ih => rw [maskOf,mask_or,mask_here,ih,List.mem_cons,eq_comm (a := y)]

def clearMask (M : Fin 34 → ℕ) (I : List (Fin 34)) : Bool :=
  let t := maskOf I
  I.all (fun x => (M x &&& t) == 0)

theorem clearMask_sound {I : List (Fin 34)} (c : clearMask M I = true) :
    ∀ x ∈ I.toFinset, ∀ y ∈ I.toFinset, maskEdge M x y = false := by
  intro x a y b
  have h := congrArg (fun n : ℕ => n.testBit y.val)
    (eq_of_beq (List.all_eq_true.mp c x (List.mem_toFinset.mp a)))
  have t : (maskOf I).testBit y.val = true := in_maskOf.mpr (List.mem_toFinset.mp b)
  simpa [t,maskEdge] using h

def Slots.missing (S : Slots) (a : Fin 6) (u : ℕ) : Bool :=
  ((u &&& (S.no a ||| S.full)) == u) && ((u &&& S.yes a) == 0)

theorem Slots.Valid.missing (s : S.Valid L p) {a : Fin 6} {x : Fin 34} {u : ℕ}
    (check : S.missing a u = true) (atX : InMask x u) : p a ∉ L x := by
  obtain ⟨r,t⟩ := Bool.and_eq_true_iff.mp check
  have f := congrArg (fun n : ℕ => n.testBit x.val) (eq_of_beq r)
  have g := congrArg (fun n : ℕ => n.testBit x.val) (eq_of_beq t)
  unfold InMask at atX
  simp [atX] at f g
  intro h
  have := s.available h
  simp [blocked,g] at this
  simp [this.1,this.2] at f

inductive Branch34 where
  | demand (x y : Fin 34) (k : Fin 6) (child : Fin 6 → Branch34)
  | split (a : Fin 6) (x : Fin 34) (yes no : Branch34)
  | hit (a b : Fin 6) (I : List (Fin 34))
  | cross (a : Fin 6) (x : Fin 34)
  | unused

def Branch34.check (M : Fin 34 → ℕ) : Branch34 → Slots → Bool
  | .demand x y k child, S =>
    demandAt false (maskEdge M) x y && (decide (k = 5) || S.freeFrom k) &&
    decide (∀ i, i ≤ k → S.blocked i x = true ∨ S.blocked i y = true ∨
      check M (child i) ((S.take M i x).take M i y) = true)
  | .split a x yes no, S => check M yes (S.take M a x) && check M no (S.skip a x)
  | .hit a b I, S =>
    decide (a ≠ b ∧ I.toFinset.card = 8) && clearMask M I &&
      S.missing a (maskOf I) && S.missing b (maskOf I)
  | .cross a x, S => S.missing a (M x ||| bitAt x)
  | .unused, _ => false

structure Marked34 (M : Fin 34 → ℕ) (L : Fin 34 → Finset (Fin 6)) : Prop where
  rules : LabelRules (maskEdge M) L false
  two : ∀ x, (L x).card ≤ 2
  cover : ∀ x a, a ∉ L x → ∃ y, InMask y (M x) ∧ a ∈ L y

theorem Branch34.sound (r : Marked34 M L) (t : Branch34)
    (s : S.Valid L p) (checked : t.check M S = true) : False := by
  induction t generalizing S p with
  | unused => contradiction
  | cross a x =>
    have miss (y : Fin 34) := s.missing (a := a) (x := y) (u := M x ||| bitAt x) checked
    obtain ⟨y,m,h⟩ := r.cover x (p a) (miss x (mask_or.mpr (.inr (mask_here.mpr rfl))))
    exact miss y (mask_or.mpr (.inl m)) h
  | hit a b I =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at checked
    obtain ⟨⟨⟨⟨ne,n⟩,clear⟩,u⟩,v⟩ := checked
    obtain ⟨x,m,h⟩ := r.rules.hit _ n (clearMask_sound clear) _ _ (p.injective.ne ne)
    have b := in_maskOf.mpr (List.mem_toFinset.mp m)
    exact h.elim (s.missing u b) (s.missing v b)
  | split a x _ _ yes no =>
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp checked
    by_cases h : p a ∈ L x
    · exact yes (s.take r.rules r.two h) left
    · exact no (s.skip h) right
  | demand x y k child ih =>
    simp only [check,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at checked
    obtain ⟨⟨d,free⟩,all⟩ := checked
    obtain ⟨z,hx,hy⟩ := r.rules.pair x y d
    obtain ⟨q,w,i,le,rfl⟩ := s.rename free.symm z
    exact ih i ((w.take r.rules r.two hx).take r.rules r.two hy)
      (((all i le).resolve_left (by simp [w.available hx])).resolve_left (by simp [w.available hy]))

def extraMasks : List (Fin 34 × Fin 34) → Fin 34 → ℕ
  | [], x => base34.getD x.val 0
  | (u,v) :: tail, x => extraMasks tail x |||
      (if x = u then bitAt v else 0) ||| (if x = v then bitAt u else 0)

theorem extraMasks_eq (F : List (Fin 34 × Fin 34)) (x y : Fin 34) :
    maskEdge (extraMasks F) x y = moreEdges34 F x y := by
  induction F with
  | nil => simp [maskEdge,extraMasks,moreEdges34,bitGraph]
  | cons uv F ih =>
    obtain ⟨u,v⟩ := uv
    apply Bool.eq_iff_iff.mpr
    simp only [maskEdge,extraMasks,Nat.testBit_or,Bool.or_eq_true] at *
    rw [ih]
    have atIf (i j : Fin 34) : (if x = i then bitAt j else 0).testBit y.val = true ↔
        x = i ∧ y = j := by
      by_cases h : x = i
      · rw [ite_eq_left h,and_iff_right h]
        exact mask_here.trans eq_comm
      · simp [h]
    rw [atIf,atIf]
    simp only [moreEdges34,Bool.or_eq_true,List.contains_iff_mem,List.mem_cons,Prod.mk.injEq]
    tauto

def trial34 (F : List (Fin 34 × Fin 34)) (high : ℕ) (t : Branch34) : Bool :=
  let M := extraMasks F
  decide (∀ x, 7 + (if high.testBit x.val then 1 else 0) ≤
    (univ.filter (fun y => maskEdge M x y = true)).card) &&
  t.check M (Slots.start high)

def Excluded34 (F : List (Fin 34 × Fin 34)) : Prop :=
  ∀ (X : Fin 34 → Finset (Fin 34)) (v : Fin 34 ≃ Fin 34), Represents X (moreEdges34 F) v →
    ∀ L : Fin 34 → Finset (Fin 6), layerTest 9 6 30 118 134 X L false = false

set_option maxHeartbeats 1200000 in
theorem trial34_sound {F : List (Fin 34 × Fin 34)} {high : ℕ} {t : Branch34}
    (test : trial34 F high t = true) : Excluded34 F := by
  intro X v copy L
  cases ok : layerTest 9 6 30 118 134 X L false with
  | false => rfl
  | true =>
    unfold trial34 at test
    obtain ⟨degrees,checked⟩ := Bool.and_eq_true_iff.mp test
    let D := extraMasks F
    have c : Represents X (maskEdge D) v := by
      intro x y
      unfold D
      rw [extraMasks_eq]
      exact copy x y
    obtain ⟨deg,_,_,cover,_⟩ := Frozen.conditions ok
    have cap (x : Fin 34) :
        (L (v x)).card + (if high.testBit x.val then 1 else 0) ≤ 2 := by
      let U := univ.filter (fun y => maskEdge D x y = true)
      have sub : U.image v ⊆ X (v x) := by
        intro y m
        obtain ⟨z,a,rfl⟩ := mem_image.mp m
        exact (c x z).mp (mem_filter.mp a).2
      have bd := card_le_card sub
      rw [card_image_of_injective _ v.injective] at bd
      have low := (of_decide_eq_true degrees x).trans bd
      have := deg (v x)
      omega
    have r : Marked34 D (fun x => L (v x)) := by
      refine ⟨rules_of_layer ok c,fun x => by have := cap x; omega,?_⟩
      intro x a out
      obtain ⟨y,m,u⟩ := cover _ a out
      obtain ⟨z,rfl⟩ := v.surjective y
      exact ⟨z,(c x z).mpr m,u⟩
    apply False.elim
    apply Branch34.sound (p := Equiv.refl _) r t _ checked
    refine ⟨?_,?_,?_,?_⟩
    · simp [Slots.start,InMask]
    · simp [Slots.start,InMask]
    · intro x m a u b w ne
      have h := cap x
      rw [ite_eq_left (show high.testBit x.val = true from m)] at h
      exact (ne (card_le_one_iff.mp (by omega : (L (v x)).card ≤ 1) u w)).elim
    · simp [Slots.start,InMask]

end Erdos151
