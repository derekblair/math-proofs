import LRATK2.Checker

set_option Elab.async false

namespace LRATK2

/-- Semantic soundness invariant on a clause database: every stored clause is entailed by `F`. -/
def DBSound (fuel : Nat) (F : CNF) (db : ClauseDB) : Prop :=
  ∀ id c, Trie4.get fuel db id = some c → Entails F c

/-! ### Group A — Literal & Clause Semantics -/

theorem Lit.eval_neg (σ : Nat → Bool) (l : Lit) :
    Lit.eval σ (Lit.neg l) = !(Lit.eval σ l) := by
  unfold Lit.eval Lit.neg Lit.var Lit.pol
  rcases Nat.mod_two_eq_zero_or_one l with hm | hm
  · have hm0 : l % 2 = 0 := hm
    have hbeq : Nat.beq (Nat.mod l 2) 0 = true := by
      show Nat.beq (l % 2) 0 = true
      rw [hm0]; rfl
    rw [hbeq]
    dsimp
    have hdm : 2 * (l / 2) = l := by
      have h := Nat.div_add_mod l 2
      rw [hm0, Nat.add_zero] at h
      exact h
    have hd : Nat.div (l + 1) 2 = Nat.div l 2 := by
      show (l + 1) / 2 = l / 2
      calc (l + 1) / 2
          = (2 * (l / 2) + 1) / 2 := by rw [hdm]
        _ = l / 2 + 1 / 2 := Nat.mul_add_div (by decide : 0 < 2) (l / 2) 1
        _ = l / 2 := rfl
    have hm1 : (l + 1) % 2 = 1 := by
      calc (l + 1) % 2
          = (2 * (l / 2) + 1) % 2 := by rw [hdm]
        _ = 1 := Nat.mul_add_mod 2 (l / 2) 1
    have hm' : Nat.beq (Nat.mod (l + 1) 2) 0 = false := by
      show Nat.beq ((l + 1) % 2) 0 = false
      rw [hm1]; rfl
    rw [hd, hm']
    cases σ (Nat.div l 2) <;> rfl
  · have hm1 : l % 2 = 1 := hm
    have hbeq : Nat.beq (Nat.mod l 2) 0 = false := by
      show Nat.beq (l % 2) 0 = false
      rw [hm1]; rfl
    rw [hbeq]
    dsimp
    have hdm : 2 * (l / 2) + 1 = l := by
      have h := Nat.div_add_mod l 2
      rw [hm1] at h
      exact h
    have hsub : l - 1 = 2 * (l / 2) := by
      calc l - 1
          = (2 * (l / 2) + 1) - 1 := by rw [hdm]
        _ = 2 * (l / 2) := Nat.add_sub_cancel (2 * (l / 2)) 1
    have hd : Nat.div (l - 1) 2 = Nat.div l 2 := by
      show (l - 1) / 2 = l / 2
      rw [hsub, Nat.mul_div_right _ (by decide : 0 < 2)]
    have hm0 : (l - 1) % 2 = 0 := by
      rw [hsub, Nat.mul_mod_right]
    have hm' : Nat.beq (Nat.mod (l - 1) 2) 0 = true := by
      show Nat.beq ((l - 1) % 2) 0 = true
      rw [hm0]; rfl
    rw [hd, hm']
    cases σ (Nat.div l 2) <;> rfl

theorem Clause.eval_false_mem {σ : Nat → Bool} {c : Clause}
    (h : Clause.eval σ c = false) {l : Lit} (hl : l ∈ c) : Lit.eval σ l = false := by
  unfold Clause.eval at h
  rw [List.any_eq_false] at h
  cases hlt : Lit.eval σ l with
  | false => rfl
  | true => exact absurd hlt (h l hl)

theorem Clause.eval_true_of_mem {σ : Nat → Bool} {c : Clause} {l : Lit}
    (hl : l ∈ c) (he : Lit.eval σ l = true) : Clause.eval σ c = true := by
  unfold Clause.eval
  rw [List.any_eq_true]
  exact ⟨l, hl, he⟩

theorem Clause.eval_nil (σ : Nat → Bool) : Clause.eval σ [] = false := rfl

theorem unsat_of_entails_nil {F : CNF} (h : Entails F []) : ¬ ∃ σ, F.Sat σ := by
  rintro ⟨σ, hσ⟩
  have hc : Clause.Sat σ [] := h σ hσ
  simp [Clause.Sat, Clause.eval] at hc

/-! ### Group B — `BitAssign` Soundness -/

theorem BitAssign.has_eq_testBit (a : BitAssign) (l : Lit) :
    BitAssign.has a l = Nat.testBit a l := by
  unfold BitAssign.has
  rw [← Nat.decide_shiftRight_mod_two_eq_one, Bool.eq_iff_iff]
  change (Nat.beq (1 &&& (a >>> l)) 1 = true) ↔ (decide ((a >>> l) % 2 = 1) = true)
  simp only [Nat.one_and_eq_mod_two, Nat.beq_eq, decide_eq_true_eq]

theorem BitAssign.sat_empty (σ : Nat → Bool) : BitAssign.Sat σ BitAssign.empty := by
  intro l hl
  rw [BitAssign.has_eq_testBit] at hl
  simp [BitAssign.empty, Nat.zero_testBit] at hl

theorem BitAssign.has_add_iff (a : BitAssign) (l l' : Lit) :
    BitAssign.has (BitAssign.add a l) l' = (BitAssign.has a l' || decide (l' = l)) := by
  rw [BitAssign.has_eq_testBit, BitAssign.has_eq_testBit]
  unfold BitAssign.add
  change Nat.testBit (a ||| (1 <<< l)) l' = (Nat.testBit a l' || decide (l' = l))
  rw [Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases h : l' = l
  · subst h
    simp
  · have hfalse : (decide (l' ≥ l) && Nat.testBit 1 (l' - l)) = false := by
      cases hge : decide (l' ≥ l)
      · rfl
      · have hle : l ≤ l' := of_decide_eq_true hge
        have hlt : l < l' := Nat.lt_of_le_of_ne hle (Ne.symm h)
        have hne : l' - l ≠ 0 := Nat.sub_ne_zero_of_lt hlt
        have htb : Nat.testBit 1 (l' - l) = false := by
          cases h1 : Nat.testBit 1 (l' - l)
          · rfl
          · exfalso; exact hne (Nat.testBit_one_eq_true_iff_self_eq_zero.mp h1)
        simp [htb]
    simp [h, hfalse]

theorem BitAssign.sat_add {σ : Nat → Bool} {a : BitAssign} {l : Lit}
    (ha : BitAssign.Sat σ a) (hl : Lit.eval σ l = true) :
    BitAssign.Sat σ (BitAssign.add a l) := by
  intro l' h'
  rw [BitAssign.has_add_iff, Bool.or_eq_true] at h'
  rcases h' with ha' | heq
  · exact ha l' ha'
  · have hll : l' = l := of_decide_eq_true heq
    subst hll
    exact hl

/-! ### Group C — `Trie4` & `ClauseDB` Soundness -/

private theorem Trie4.get_zero (t : Trie4 α) (k : Nat) :
    Trie4.get 0 t k =
      Bool.casesOn (Nat.beq k 0) none
        (Trie4.casesOn t none fun v _ _ _ _ => v) := rfl

private theorem Trie4.get_succ (f : Nat) (t : Trie4 α) (k : Nat) :
    Trie4.get (f + 1) t k =
      Trie4.casesOn t none (fun v c0 c1 c2 c3 =>
        Bool.casesOn (Nat.beq k 0)
          (let q := Nat.div k 4
           let r := Nat.mod k 4
           Bool.casesOn (Nat.ble r 1)
             (Bool.casesOn (Nat.beq r 2) (Trie4.get f c3 q) (Trie4.get f c2 q))
             (Bool.casesOn (Nat.beq r 0) (Trie4.get f c1 q) (Trie4.get f c0 q)))
          v) := rfl

private theorem Trie4.set_zero (t : Trie4 α) (k : Nat) (x : Option α) :
    Trie4.set 0 t k x =
      Bool.casesOn (Nat.beq k 0) t
        (Trie4.casesOn t (.node x .empty .empty .empty .empty)
          fun _ c0 c1 c2 c3 => .node x c0 c1 c2 c3) := rfl

private theorem Trie4.set_succ (f : Nat) (t : Trie4 α) (k : Nat) (x : Option α) :
    Trie4.set (f + 1) t k x =
      let e := Trie4.empty
      Trie4.casesOn t
        (Bool.casesOn (Nat.beq k 0)
          (let q := Nat.div k 4; let r := Nat.mod k 4
           Bool.casesOn (Nat.ble r 1)
             (Bool.casesOn (Nat.beq r 2) (.node none e e e (Trie4.set f e q x)) (.node none e e (Trie4.set f e q x) e))
             (Bool.casesOn (Nat.beq r 0) (.node none e (Trie4.set f e q x) e e) (.node none (Trie4.set f e q x) e e e)))
          (.node x e e e e))
        fun v c0 c1 c2 c3 =>
          Bool.casesOn (Nat.beq k 0)
            (let q := Nat.div k 4; let r := Nat.mod k 4
             Bool.casesOn (Nat.ble r 1)
               (Bool.casesOn (Nat.beq r 2) (.node v c0 c1 c2 (Trie4.set f c3 q x)) (.node v c0 c1 (Trie4.set f c2 q x) c3))
               (Bool.casesOn (Nat.beq r 0) (.node v c0 (Trie4.set f c1 q x) c2 c3) (.node v (Trie4.set f c0 q x) c1 c2 c3)))
            (.node x c0 c1 c2 c3) := rfl

theorem Trie4.get_empty (fuel : Nat) (k : Nat) :
    Trie4.get fuel (.empty : Trie4 α) k = none := by
  cases fuel with
  | zero =>
    rw [Trie4.get_zero]
    cases Nat.beq k 0 <;> rfl
  | succ f =>
    rw [Trie4.get_succ]

private theorem mod4_cases (n : Nat) :
    Nat.mod n 4 = 0 ∨ Nat.mod n 4 = 1 ∨ Nat.mod n 4 = 2 ∨ Nat.mod n 4 = 3 := by
  change n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3
  omega

private theorem pick4_0 {α : Type u} {a0 a1 a2 a3 : α} {r : Nat} (h : r = 0) :
    Bool.rec (Bool.rec a3 a2 (Nat.beq r 2)) (Bool.rec a1 a0 (Nat.beq r 0)) (Nat.ble r 1) = a0 := by
  subst h; rfl

private theorem pick4_1 {α : Type u} {a0 a1 a2 a3 : α} {r : Nat} (h : r = 1) :
    Bool.rec (Bool.rec a3 a2 (Nat.beq r 2)) (Bool.rec a1 a0 (Nat.beq r 0)) (Nat.ble r 1) = a1 := by
  subst h; rfl

private theorem pick4_2 {α : Type u} {a0 a1 a2 a3 : α} {r : Nat} (h : r = 2) :
    Bool.rec (Bool.rec a3 a2 (Nat.beq r 2)) (Bool.rec a1 a0 (Nat.beq r 0)) (Nat.ble r 1) = a2 := by
  subst h; rfl

private theorem pick4_3 {α : Type u} {a0 a1 a2 a3 : α} {r : Nat} (h : r = 3) :
    Bool.rec (Bool.rec a3 a2 (Nat.beq r 2)) (Bool.rec a1 a0 (Nat.beq r 0)) (Nat.ble r 1) = a3 := by
  subst h; rfl

theorem Trie4.get_set_cases (fs fg : Nat) (t : Trie4 α) (k j : Nat) (x : Option α) :
    Trie4.get fg (Trie4.set fs t k x) j = Trie4.get fg t j ∨
    Trie4.get fg (Trie4.set fs t k x) j = x := by
  induction fs generalizing fg t k j with
  | zero =>
    rw [Trie4.set_zero]
    cases hk : Nat.beq k 0
    · exact Or.inl rfl
    · cases fg with
      | zero =>
        rw [Trie4.get_zero, Trie4.get_zero]
        cases hj : Nat.beq j 0
        · exact Or.inl rfl
        · cases t <;> exact Or.inr rfl
      | succ fg' =>
        rw [Trie4.get_succ, Trie4.get_succ]
        cases t with
        | empty =>
          dsimp
          cases hj : Nat.beq j 0
          · dsimp
            rcases mod4_cases j with hj4 | hj4 | hj4 | hj4
            · rw [pick4_0 (h := hj4)]; simp [Trie4.get_empty]
            · rw [pick4_1 (h := hj4)]; simp [Trie4.get_empty]
            · rw [pick4_2 (h := hj4)]; simp [Trie4.get_empty]
            · rw [pick4_3 (h := hj4)]; simp [Trie4.get_empty]
          · exact Or.inr rfl
        | node v c0 c1 c2 c3 =>
          dsimp
          cases hj : Nat.beq j 0
          · exact Or.inl rfl
          · exact Or.inr rfl
  | succ fs' ih =>
    rw [Trie4.set_succ]
    cases hk : Nat.beq k 0
    · cases fg with
      | zero =>
        rw [Trie4.get_zero, Trie4.get_zero]
        cases t with
        | empty =>
          dsimp
          rcases mod4_cases k with hk4 | hk4 | hk4 | hk4
          · rw [pick4_0 (h := hk4)]; dsimp; cases Nat.beq j 0 <;> exact Or.inl rfl
          · rw [pick4_1 (h := hk4)]; dsimp; cases Nat.beq j 0 <;> exact Or.inl rfl
          · rw [pick4_2 (h := hk4)]; dsimp; cases Nat.beq j 0 <;> exact Or.inl rfl
          · rw [pick4_3 (h := hk4)]; dsimp; cases Nat.beq j 0 <;> exact Or.inl rfl
        | node v c0 c1 c2 c3 =>
          dsimp
          rcases mod4_cases k with hk4 | hk4 | hk4 | hk4
          · rw [pick4_0 (h := hk4)]; dsimp; cases Nat.beq j 0 <;> exact Or.inl rfl
          · rw [pick4_1 (h := hk4)]; dsimp; cases Nat.beq j 0 <;> exact Or.inl rfl
          · rw [pick4_2 (h := hk4)]; dsimp; cases Nat.beq j 0 <;> exact Or.inl rfl
          · rw [pick4_3 (h := hk4)]; dsimp; cases Nat.beq j 0 <;> exact Or.inl rfl
      | succ fg' =>
        cases hj : Nat.beq j 0
        · cases t with
          | empty =>
            rw [Trie4.get_empty, Trie4.get_succ]
            dsimp
            rcases mod4_cases k with hk4 | hk4 | hk4 | hk4
            · rw [pick4_0 (h := hk4)]; dsimp; rw [hj]; dsimp
              rcases mod4_cases j with hj4 | hj4 | hj4 | hj4
              · rw [pick4_0 (h := hj4)]; simpa [Trie4.get_empty] using ih fg' .empty (Nat.div k 4) (Nat.div j 4)
              · rw [pick4_1 (h := hj4)]; simp [Trie4.get_empty]
              · rw [pick4_2 (h := hj4)]; simp [Trie4.get_empty]
              · rw [pick4_3 (h := hj4)]; simp [Trie4.get_empty]
            · rw [pick4_1 (h := hk4)]; dsimp; rw [hj]; dsimp
              rcases mod4_cases j with hj4 | hj4 | hj4 | hj4
              · rw [pick4_0 (h := hj4)]; simp [Trie4.get_empty]
              · rw [pick4_1 (h := hj4)]; simpa [Trie4.get_empty] using ih fg' .empty (Nat.div k 4) (Nat.div j 4)
              · rw [pick4_2 (h := hj4)]; simp [Trie4.get_empty]
              · rw [pick4_3 (h := hj4)]; simp [Trie4.get_empty]
            · rw [pick4_2 (h := hk4)]; dsimp; rw [hj]; dsimp
              rcases mod4_cases j with hj4 | hj4 | hj4 | hj4
              · rw [pick4_0 (h := hj4)]; simp [Trie4.get_empty]
              · rw [pick4_1 (h := hj4)]; simp [Trie4.get_empty]
              · rw [pick4_2 (h := hj4)]; simpa [Trie4.get_empty] using ih fg' .empty (Nat.div k 4) (Nat.div j 4)
              · rw [pick4_3 (h := hj4)]; simp [Trie4.get_empty]
            · rw [pick4_3 (h := hk4)]; dsimp; rw [hj]; dsimp
              rcases mod4_cases j with hj4 | hj4 | hj4 | hj4
              · rw [pick4_0 (h := hj4)]; simp [Trie4.get_empty]
              · rw [pick4_1 (h := hj4)]; simp [Trie4.get_empty]
              · rw [pick4_2 (h := hj4)]; simp [Trie4.get_empty]
              · rw [pick4_3 (h := hj4)]; simpa [Trie4.get_empty] using ih fg' .empty (Nat.div k 4) (Nat.div j 4)
          | node v c0 c1 c2 c3 =>
            rw [Trie4.get_succ, Trie4.get_succ]
            dsimp
            rcases mod4_cases k with hk4 | hk4 | hk4 | hk4
            · rw [pick4_0 (h := hk4)]; dsimp; rw [hj]; dsimp
              rcases mod4_cases j with hj4 | hj4 | hj4 | hj4
              · rw [pick4_0 (h := hj4), pick4_0 (h := hj4)]; exact ih fg' c0 (Nat.div k 4) (Nat.div j 4)
              · rw [pick4_1 (h := hj4), pick4_1 (h := hj4)]; exact Or.inl rfl
              · rw [pick4_2 (h := hj4), pick4_2 (h := hj4)]; exact Or.inl rfl
              · rw [pick4_3 (h := hj4), pick4_3 (h := hj4)]; exact Or.inl rfl
            · rw [pick4_1 (h := hk4)]; dsimp; rw [hj]; dsimp
              rcases mod4_cases j with hj4 | hj4 | hj4 | hj4
              · rw [pick4_0 (h := hj4), pick4_0 (h := hj4)]; exact Or.inl rfl
              · rw [pick4_1 (h := hj4), pick4_1 (h := hj4)]; exact ih fg' c1 (Nat.div k 4) (Nat.div j 4)
              · rw [pick4_2 (h := hj4), pick4_2 (h := hj4)]; exact Or.inl rfl
              · rw [pick4_3 (h := hj4), pick4_3 (h := hj4)]; exact Or.inl rfl
            · rw [pick4_2 (h := hk4)]; dsimp; rw [hj]; dsimp
              rcases mod4_cases j with hj4 | hj4 | hj4 | hj4
              · rw [pick4_0 (h := hj4), pick4_0 (h := hj4)]; exact Or.inl rfl
              · rw [pick4_1 (h := hj4), pick4_1 (h := hj4)]; exact Or.inl rfl
              · rw [pick4_2 (h := hj4), pick4_2 (h := hj4)]; exact ih fg' c2 (Nat.div k 4) (Nat.div j 4)
              · rw [pick4_3 (h := hj4), pick4_3 (h := hj4)]; exact Or.inl rfl
            · rw [pick4_3 (h := hk4)]; dsimp; rw [hj]; dsimp
              rcases mod4_cases j with hj4 | hj4 | hj4 | hj4
              · rw [pick4_0 (h := hj4), pick4_0 (h := hj4)]; exact Or.inl rfl
              · rw [pick4_1 (h := hj4), pick4_1 (h := hj4)]; exact Or.inl rfl
              · rw [pick4_2 (h := hj4), pick4_2 (h := hj4)]; exact Or.inl rfl
              · rw [pick4_3 (h := hj4), pick4_3 (h := hj4)]; exact ih fg' c3 (Nat.div k 4) (Nat.div j 4)
        · rw [Trie4.get_succ, Trie4.get_succ]
          cases t with
          | empty =>
            dsimp
            rcases mod4_cases k with hk4 | hk4 | hk4 | hk4
            · rw [pick4_0 (h := hk4)]; dsimp; rw [hj]; exact Or.inl rfl
            · rw [pick4_1 (h := hk4)]; dsimp; rw [hj]; exact Or.inl rfl
            · rw [pick4_2 (h := hk4)]; dsimp; rw [hj]; exact Or.inl rfl
            · rw [pick4_3 (h := hk4)]; dsimp; rw [hj]; exact Or.inl rfl
          | node v c0 c1 c2 c3 =>
            dsimp
            rcases mod4_cases k with hk4 | hk4 | hk4 | hk4
            · rw [pick4_0 (h := hk4)]; dsimp; rw [hj]; exact Or.inl rfl
            · rw [pick4_1 (h := hk4)]; dsimp; rw [hj]; exact Or.inl rfl
            · rw [pick4_2 (h := hk4)]; dsimp; rw [hj]; exact Or.inl rfl
            · rw [pick4_3 (h := hk4)]; dsimp; rw [hj]; exact Or.inl rfl
    · cases fg with
      | zero =>
        rw [Trie4.get_zero, Trie4.get_zero]
        cases t <;> dsimp <;> cases Nat.beq j 0
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
      | succ fg' =>
        rw [Trie4.get_succ, Trie4.get_succ]
        cases t with
        | empty =>
          dsimp
          cases Nat.beq j 0
          · dsimp
            rcases mod4_cases j with hj4 | hj4 | hj4 | hj4
            · rw [pick4_0 (h := hj4)]; simp [Trie4.get_empty]
            · rw [pick4_1 (h := hj4)]; simp [Trie4.get_empty]
            · rw [pick4_2 (h := hj4)]; simp [Trie4.get_empty]
            · rw [pick4_3 (h := hj4)]; simp [Trie4.get_empty]
          · exact Or.inr rfl
        | node v c0 c1 c2 c3 =>
          dsimp
          cases Nat.beq j 0
          · exact Or.inl rfl
          · exact Or.inr rfl

theorem dbSound_set {fg fs : Nat} {F : CNF} {db : ClauseDB} {id : Nat} {c : Clause}
    (hdb : DBSound fg F db) (hc : Entails F c) :
    DBSound fg F (Trie4.set fs db id (some c)) := by
  intro j c' hj
  rcases Trie4.get_set_cases fs fg db id j (some c) with hleft | hright
  · rw [hleft] at hj
    exact hdb j c' hj
  · rw [hright] at hj
    cases hj
    exact hc

theorem dbSound_del {fg fs : Nat} {F : CNF} {db : ClauseDB} {id : Nat}
    (hdb : DBSound fg F db) :
    DBSound fg F (Trie4.set fs db id none) := by
  intro j c' hj
  rcases Trie4.get_set_cases fs fg db id j none with hleft | hright
  · rw [hleft] at hj
    exact hdb j c' hj
  · rw [hright] at hj
    cases hj

theorem dbSound_delList {fg fs : Nat} {F : CNF} {db : ClauseDB} {ids : List Nat}
    (hdb : DBSound fg F db) :
    DBSound fg F (ClauseDB.delList fs db ids) := by
  induction ids generalizing db with
  | nil => exact hdb
  | cons id ids ih => exact ih (dbSound_del hdb)

theorem dbSound_insertList {fg fs : Nat} {F : CNF} {db : ClauseDB} {cs : List (Nat × Clause)}
    (hdb : DBSound fg F db) (hcs : ∀ p ∈ cs, Entails F p.2) :
    DBSound fg F (ClauseDB.insertList fs db cs) := by
  induction cs generalizing db with
  | nil => exact hdb
  | cons p rest ih =>
    apply ih (dbSound_set hdb (hcs p List.mem_cons_self))
    intro q hq
    exact hcs q (List.mem_cons_of_mem p hq)

private theorem Trie4.ofOptList_zero (xs : List (Option α)) :
    Trie4.ofOptList 0 xs = match xs with
      | [] => .empty
      | h :: _ => .node h .empty .empty .empty .empty := rfl

private theorem Trie4.ofOptList_succ (f : Nat) (xs : List (Option α)) :
    Trie4.ofOptList (f + 1) xs = match xs with
      | [] => .empty
      | h :: rest =>
        match rest with
        | [] => .node h .empty .empty .empty .empty
        | _ =>
          let (s1, s2, s3, s0) := split4Aux rest
          let s0' := match s0 with | [] => [] | _ => none :: s0
          .node h (Trie4.ofOptList f s0') (Trie4.ofOptList f s1) (Trie4.ofOptList f s2) (Trie4.ofOptList f s3) := rfl

theorem split4Aux_mem {xs : List (Option α)} {y : Option α} :
    let (s1, s2, s3, s0) := split4Aux xs
    (y ∈ s1 ∨ y ∈ s2 ∨ y ∈ s3 ∨ y ∈ s0) → y ∈ xs := by
  induction xs with
  | nil => simp [split4Aux]
  | cons x xs ih =>
    dsimp [split4Aux]
    intro h
    rcases h with h1 | h2 | h3 | h4
    · rcases List.mem_cons.mp h1 with rfl | hy
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem x (ih (Or.inr (Or.inr (Or.inr hy))))
    · exact List.mem_cons_of_mem x (ih (Or.inl h2))
    · exact List.mem_cons_of_mem x (ih (Or.inr (Or.inl h3)))
    · exact List.mem_cons_of_mem x (ih (Or.inr (Or.inr (Or.inl h4))))

theorem Trie4.get_ofOptList_mem (fb fg : Nat) (xs : List (Option α)) (k : Nat) (c : α) :
    Trie4.get fg (Trie4.ofOptList fb xs) k = some c → some c ∈ xs := by
  induction fb generalizing fg xs k with
  | zero =>
    rw [Trie4.ofOptList_zero]
    cases xs with
    | nil =>
      rw [Trie4.get_empty]
      intro h; cases h
    | cons h t =>
      cases fg with
      | zero =>
        rw [Trie4.get_zero]
        cases Nat.beq k 0
        · intro hh; cases hh
        · intro hh; dsimp at hh; rw [hh]; exact List.mem_cons_self
      | succ fg' =>
        rw [Trie4.get_succ]
        cases Nat.beq k 0
        · dsimp
          rcases mod4_cases k with hk4 | hk4 | hk4 | hk4
          · rw [pick4_0 (h := hk4), Trie4.get_empty]; intro hh; cases hh
          · rw [pick4_1 (h := hk4), Trie4.get_empty]; intro hh; cases hh
          · rw [pick4_2 (h := hk4), Trie4.get_empty]; intro hh; cases hh
          · rw [pick4_3 (h := hk4), Trie4.get_empty]; intro hh; cases hh
        · intro hh; dsimp at hh; rw [hh]; exact List.mem_cons_self
  | succ fb' ih =>
    rw [Trie4.ofOptList_succ]
    cases xs with
    | nil =>
      rw [Trie4.get_empty]
      intro h; cases h
    | cons h rest =>
      cases rest with
      | nil =>
        cases fg with
        | zero =>
          rw [Trie4.get_zero]
          cases Nat.beq k 0
          · intro hh; cases hh
          · intro hh; dsimp at hh; rw [hh]; exact List.mem_cons_self
        | succ fg' =>
          rw [Trie4.get_succ]
          cases Nat.beq k 0
          · dsimp
            rcases mod4_cases k with hk4 | hk4 | hk4 | hk4
            · rw [pick4_0 (h := hk4), Trie4.get_empty]; intro hh; cases hh
            · rw [pick4_1 (h := hk4), Trie4.get_empty]; intro hh; cases hh
            · rw [pick4_2 (h := hk4), Trie4.get_empty]; intro hh; cases hh
            · rw [pick4_3 (h := hk4), Trie4.get_empty]; intro hh; cases hh
          · intro hh; dsimp at hh; rw [hh]; exact List.mem_cons_self
      | cons r rs =>
        dsimp
        cases fg with
        | zero =>
          rw [Trie4.get_zero]
          cases Nat.beq k 0
          · intro hh; cases hh
          · intro hh; dsimp at hh; rw [hh]; exact List.mem_cons_self
        | succ fg' =>
          rw [Trie4.get_succ]
          dsimp
          cases hk : Nat.beq k 0
          · dsimp
            have hmem_rest : ∀ y : Option α,
                (y ∈ (match (split4Aux (r :: rs)).2.2.2 with | [] => [] | _ => none :: (split4Aux (r :: rs)).2.2.2) ∧ y ≠ none) ∨
                y ∈ (split4Aux (r :: rs)).1 ∨
                y ∈ (split4Aux (r :: rs)).2.1 ∨
                y ∈ (split4Aux (r :: rs)).2.2.1 → y ∈ r :: rs := by
              intro y hy
              rcases hy with ⟨hs0, hne⟩ | hs1 | hs2 | hs3
              · cases h0 : (split4Aux (r :: rs)).2.2.2 with
                | nil => rw [h0] at hs0; cases hs0
                | cons a as =>
                  rw [h0] at hs0
                  rcases List.mem_cons.mp hs0 with rfl | htail
                  · exact absurd rfl hne
                  · have hy' : y ∈ (split4Aux (r :: rs)).2.2.2 := h0 ▸ htail
                    exact split4Aux_mem (Or.inr (Or.inr (Or.inr hy')))
              · exact split4Aux_mem (Or.inl hs1)
              · exact split4Aux_mem (Or.inr (Or.inl hs2))
              · exact split4Aux_mem (Or.inr (Or.inr (Or.inl hs3)))
            rcases mod4_cases k with hk4 | hk4 | hk4 | hk4
            · rw [pick4_0 (h := hk4)]
              intro hget
              apply List.mem_cons_of_mem h
              apply hmem_rest
              left
              exact ⟨ih fg' _ (Nat.div k 4) hget, by simp⟩
            · rw [pick4_1 (h := hk4)]
              intro hget
              apply List.mem_cons_of_mem h
              apply hmem_rest
              right; left
              exact ih fg' _ (Nat.div k 4) hget
            · rw [pick4_2 (h := hk4)]
              intro hget
              apply List.mem_cons_of_mem h
              apply hmem_rest
              right; right; left
              exact ih fg' _ (Nat.div k 4) hget
            · rw [pick4_3 (h := hk4)]
              intro hget
              apply List.mem_cons_of_mem h
              apply hmem_rest
              right; right; right
              exact ih fg' _ (Nat.div k 4) hget
          · intro hh; dsimp at hh; rw [hh]; exact List.mem_cons_self

theorem dbSound_ofCNF (fuel : Nat) (F : CNF) : DBSound fuel F (ClauseDB.ofCNF fuel F) := by
  intro id c h
  have hmem : some c ∈ none :: F.map some :=
    Trie4.get_ofOptList_mem fuel fuel (none :: F.map some) id c h
  rcases List.mem_cons.mp hmem with hnone | hmap
  · cases hnone
  · rw [List.mem_map] at hmap
    rcases hmap with ⟨c', hc', heq⟩
    cases heq
    intro σ hF
    exact hF c hc'

/-! ### Group D — RUP Step Soundness -/

theorem assignNeg_sound {σ : Nat → Bool} {a : BitAssign} {c : Clause}
    (ha : BitAssign.Sat σ a) (hc : Clause.eval σ c = false) :
    ∃ a', assignNeg a c = some a' ∧ BitAssign.Sat σ a' := by
  induction c generalizing a with
  | nil => exact ⟨a, rfl, ha⟩
  | cons l ls ih =>
    have hl : Lit.eval σ l = false := Clause.eval_false_mem hc List.mem_cons_self
    have hls : Clause.eval σ ls = false := by
      unfold Clause.eval at hc ⊢
      rw [List.any_eq_false] at hc ⊢
      intro x hx
      exact hc x (List.mem_cons_of_mem l hx)
    have hhas : BitAssign.has a l = false := by
      cases h : BitAssign.has a l
      · rfl
      · have ht : Lit.eval σ l = true := ha l h
        rw [hl] at ht
        cases ht
    unfold assignNeg
    rw [hhas]
    dsimp
    have hneg : Lit.eval σ (Lit.neg l) = true := by
      rw [Lit.eval_neg, hl]; rfl
    exact ih (BitAssign.sat_add ha hneg) hls

private theorem reduceAux_cons_none (a : BitAssign) (l : Lit) (ls : Clause) :
    reduceAux a none (l :: ls) =
      Bool.casesOn (BitAssign.has a (Lit.neg l))
        (reduceAux a (some l) ls)
        (reduceAux a none ls) := rfl

private theorem reduceAux_cons_some (a : BitAssign) (u0 l : Lit) (ls : Clause) :
    reduceAux a (some u0) (l :: ls) =
      Bool.casesOn (BitAssign.has a (Lit.neg l))
        (Bool.casesOn (Nat.beq u0 l) .nonUnit (reduceAux a (some u0) ls))
        (reduceAux a (some u0) ls) := rfl

theorem reduceAux_conflict {σ : Nat → Bool} {a : BitAssign} {u : Option Lit} {c : Clause}
    (ha : BitAssign.Sat σ a) (h : reduceAux a u c = .conflict) :
    u = none ∧ ∀ l ∈ c, Lit.eval σ l = false := by
  induction c generalizing u with
  | nil =>
    cases u with
    | none => exact ⟨rfl, by simp⟩
    | some u0 => simp [reduceAux] at h
  | cons l ls ih =>
    cases u with
    | none =>
      rw [reduceAux_cons_none] at h
      cases hb : BitAssign.has a (Lit.neg l)
      · rw [hb] at h; dsimp at h
        have hbad := (ih h).1
        cases hbad
      · rw [hb] at h; dsimp at h
        have hnegt : Lit.eval σ (Lit.neg l) = true := ha (Lit.neg l) hb
        have hl : Lit.eval σ l = false := by
          rw [Lit.eval_neg] at hnegt
          cases hlt : Lit.eval σ l <;> simp_all
        rcases ih h with ⟨_, hls⟩
        refine ⟨rfl, ?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hl
        · exact hls x hx'
    | some u0 =>
      rw [reduceAux_cons_some] at h
      cases hb : BitAssign.has a (Lit.neg l)
      · rw [hb] at h; dsimp at h
        cases hbeq : Nat.beq u0 l
        · rw [hbeq] at h; cases h
        · rw [hbeq] at h; dsimp at h
          have hbad := (ih h).1
          cases hbad
      · rw [hb] at h; dsimp at h
        have hbad := (ih h).1
        cases hbad

theorem reduceAux_unit {σ : Nat → Bool} {a : BitAssign} {u : Option Lit} {c : Clause} {w : Lit}
    (ha : BitAssign.Sat σ a) (h : reduceAux a u c = .unit w) :
    (∀ u0, u = some u0 → u0 = w) ∧ ∀ l ∈ c, l ≠ w → Lit.eval σ l = false := by
  induction c generalizing u with
  | nil =>
    cases u with
    | none => simp [reduceAux] at h
    | some u0 =>
      simp [reduceAux] at h
      subst h
      exact ⟨fun _ hu => (by cases hu; rfl), by simp⟩
  | cons l ls ih =>
    cases u with
    | none =>
      rw [reduceAux_cons_none] at h
      cases hb : BitAssign.has a (Lit.neg l)
      · rw [hb] at h; dsimp at h
        rcases ih h with ⟨hu, hls⟩
        have hlw : l = w := hu l rfl
        refine ⟨fun _ hcon => (by cases hcon), ?_⟩
        intro x hx hxne
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact absurd hlw hxne
        · exact hls x hx' hxne
      · rw [hb] at h; dsimp at h
        have hnegt : Lit.eval σ (Lit.neg l) = true := ha (Lit.neg l) hb
        have hl : Lit.eval σ l = false := by
          rw [Lit.eval_neg] at hnegt
          cases hlt : Lit.eval σ l <;> simp_all
        rcases ih h with ⟨_, hls⟩
        refine ⟨fun _ hcon => (by cases hcon), ?_⟩
        intro x hx hxne
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hl
        · exact hls x hx' hxne
    | some u0 =>
      rw [reduceAux_cons_some] at h
      cases hb : BitAssign.has a (Lit.neg l)
      · rw [hb] at h; dsimp at h
        cases hbeq : Nat.beq u0 l
        · rw [hbeq] at h; cases h
        · rw [hbeq] at h; dsimp at h
          rcases ih h with ⟨hu, hls⟩
          have huw : u0 = w := hu u0 rfl
          have hul : u0 = l := Nat.eq_of_beq_eq_true hbeq
          have hlw : l = w := hul.symm.trans huw
          refine ⟨fun u1 hu1 => (by cases hu1; exact huw), ?_⟩
          intro x hx hxne
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact absurd hlw hxne
          · exact hls x hx' hxne
      · rw [hb] at h; dsimp at h
        have hnegt : Lit.eval σ (Lit.neg l) = true := ha (Lit.neg l) hb
        have hl : Lit.eval σ l = false := by
          rw [Lit.eval_neg] at hnegt
          cases hlt : Lit.eval σ l <;> simp_all
        rcases ih h with ⟨hu, hls⟩
        refine ⟨hu, ?_⟩
        intro x hx hxne
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hl
        · exact hls x hx' hxne

theorem reduceAux_conflict_false {σ : Nat → Bool} {a : BitAssign} {c : Clause}
    (ha : BitAssign.Sat σ a) (hc : Clause.Sat σ c) (h : reduceAux a none c = .conflict) : False := by
  have hmem := (reduceAux_conflict ha h).2
  unfold Clause.Sat Clause.eval at hc
  rw [List.any_eq_true] at hc
  rcases hc with ⟨l, hl, hlt⟩
  have hlf := hmem l hl
  rw [hlt] at hlf
  cases hlf

theorem reduceAux_unit_eval {σ : Nat → Bool} {a : BitAssign} {c : Clause} {w : Lit}
    (ha : BitAssign.Sat σ a) (hc : Clause.Sat σ c) (h : reduceAux a none c = .unit w) :
    Lit.eval σ w = true := by
  have hmem := (reduceAux_unit ha h).2
  unfold Clause.Sat Clause.eval at hc
  rw [List.any_eq_true] at hc
  rcases hc with ⟨l, hl, hlt⟩
  by_cases hlw : l = w
  · subst hlw; exact hlt
  · have hlf := hmem l hl hlw
    rw [hlt] at hlf
    cases hlf

theorem checkHints_sound {fuel : Nat} {F : CNF} {db : ClauseDB} {σ : Nat → Bool}
    {a : BitAssign} {hints : List Nat}
    (hdb : DBSound fuel F db) (hF : F.Sat σ) (ha : BitAssign.Sat σ a)
    (hok : checkHints fuel db a hints = true) : False := by
  induction hints generalizing a with
  | nil => simp [checkHints] at hok
  | cons h hs ih =>
    unfold checkHints at hok
    cases hget : Trie4.get fuel db h with
    | none =>
      rw [hget] at hok
      cases hok
    | some cl =>
      rw [hget] at hok
      dsimp at hok
      have hcl : Clause.Sat σ cl := hdb h cl hget σ hF
      cases hred : reduceAux a none cl with
      | conflict =>
        exact reduceAux_conflict_false ha hcl hred
      | unit u =>
        rw [hred] at hok
        have hu : Lit.eval σ u = true := reduceAux_unit_eval ha hcl hred
        exact ih (BitAssign.sat_add ha hu) hok
      | nonUnit =>
        rw [hred] at hok
        cases hok

theorem checkRup_sound {fuel : Nat} {F : CNF} {db : ClauseDB} {c : Clause} {hints : List Nat}
    (hdb : DBSound fuel F db) (hok : checkRup fuel db c hints = true) : Entails F c := by
  intro σ hF
  unfold Clause.Sat
  cases hc : Clause.eval σ c with
  | true => rfl
  | false =>
    obtain ⟨a, ha_eq, ha_sat⟩ := assignNeg_sound (BitAssign.sat_empty σ) hc
    unfold checkRup at hok
    rw [ha_eq] at hok
    exact False.elim (checkHints_sound hdb hF ha_sat hok)

/-! ### Group E — Main Checker & Compositional Chunk Soundness -/

theorem runSteps_sound (fuel : Nat) (F : CNF) (db : ClauseDB) (P : Proof)
    (hdb : DBSound fuel F db) :
    match runSteps fuel db P with
    | .unsat  => ¬ ∃ σ, F.Sat σ
    | .ok db' => DBSound fuel F db'
    | .err    => True := by
  induction P generalizing db with
  | nil => exact hdb
  | cons act rest ih =>
    cases act with
    | addRup id c hints =>
      unfold runSteps
      cases hr : checkRup fuel db c hints
      · trivial
      · exact ih (Trie4.set fuel db id (some c)) (dbSound_set hdb (checkRup_sound hdb hr))
    | del ids =>
      unfold runSteps
      exact ih (ClauseDB.delList fuel db ids) (dbSound_delList hdb)
    | addEmpty id hints =>
      unfold runSteps
      cases hr : checkRup fuel db [] hints
      · trivial
      · exact unsat_of_entails_nil (checkRup_sound hdb hr)

theorem runSteps_added_sound (fuel : Nat) (F : CNF) (db : ClauseDB) (P : Proof)
    (hdb : DBSound fuel F db) (hne : runSteps fuel db P ≠ .err) :
    ∀ p ∈ addedClauses P, Entails F p.2 := by
  induction P generalizing db with
  | nil =>
    intro p hp
    cases hp
  | cons act rest ih =>
    cases act with
    | addRup id c hints =>
      unfold runSteps at hne
      cases hr : checkRup fuel db c hints
      · rw [hr] at hne
        exact absurd rfl hne
      · rw [hr] at hne
        dsimp at hne
        have hc : Entails F c := checkRup_sound hdb hr
        have hrest := ih (Trie4.set fuel db id (some c)) (dbSound_set hdb hc) hne
        intro p hp
        unfold addedClauses at hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact hc
        · exact hrest p hp'
    | del ids =>
      unfold runSteps at hne
      intro p hp
      exact ih (ClauseDB.delList fuel db ids) (dbSound_delList hdb) hne p hp
    | addEmpty id hints =>
      intro p hp
      cases hp

theorem checkWithFuel_sound (fuel : Nat) (F : CNF) (P : Proof)
    (h : checkWithFuel fuel F P = true) : ¬ ∃ σ, F.Sat σ := by
  have hs := runSteps_sound fuel F (ClauseDB.ofCNF fuel F) P (dbSound_ofCNF fuel F)
  unfold checkWithFuel at h
  cases hrun : runSteps fuel (ClauseDB.ofCNF fuel F) P with
  | unsat =>
    rw [hrun] at hs
    exact hs
  | ok db' =>
    rw [hrun] at h
    cases h
  | err =>
    rw [hrun] at h
    cases h

theorem check_sound (F : CNF) (P : Proof) (h : check F P = true) : ¬ ∃ σ, F.Sat σ :=
  checkWithFuel_sound defaultFuel F P h

theorem checkChunk_sound (fuel : Nat) (F : CNF) (db : ClauseDB) (P : Proof)
    (hdb : DBSound fuel F db) (hok : checkChunk fuel db P = true) :
    ∀ p ∈ addedClauses P, Entails F p.2 := by
  apply runSteps_added_sound fuel F db P hdb
  unfold checkChunk at hok
  cases hrun : runSteps fuel db P with
  | err =>
    rw [hrun] at hok
    cases hok
  | ok _ => intro h; cases h
  | unsat => intro h; cases h

theorem checkFinal_sound (fuel : Nat) (F : CNF) (db : ClauseDB) (P : Proof)
    (hdb : DBSound fuel F db) (hok : checkFinal fuel db P = true) :
    ¬ ∃ σ, F.Sat σ := by
  have hs := runSteps_sound fuel F db P hdb
  unfold checkFinal at hok
  cases hrun : runSteps fuel db P with
  | unsat =>
    rw [hrun] at hs
    exact hs
  | ok _ =>
    rw [hrun] at hok
    cases hok
  | err =>
    rw [hrun] at hok
    cases hok

/-! ### Group F — Modular Shard & Snapshot Soundness -/

theorem clauseBeq_eq {a b : Clause} (h : clauseBeq a b = true) : a = b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons _ _ => cases h
  | cons x xs ih =>
    cases b with
    | nil => cases h
    | cons y ys =>
      unfold clauseBeq at h
      cases hxy : Nat.beq x y <;> rw [hxy] at h <;> dsimp at h
      · cases h
      · rw [Nat.eq_of_beq_eq_true hxy, ih h]

theorem optClauseBeq_eq {a b : Option Clause} (h : optClauseBeq a b = true) : a = b := by
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some _ => cases h
  | some x =>
    cases b with
    | none => cases h
    | some y => exact congrArg some (clauseBeq_eq h)

private theorem ClauseDB.beq_zero (a b : ClauseDB) :
    ClauseDB.beq 0 a b =
      Trie4.casesOn a (Trie4.casesOn b true (fun _ _ _ _ _ => false)) (fun _ _ _ _ _ => false) := rfl

private theorem ClauseDB.beq_succ (f : Nat) (a b : ClauseDB) :
    ClauseDB.beq (f + 1) a b =
      Trie4.casesOn a
        (Trie4.casesOn b true (fun _ _ _ _ _ => false))
        (fun v1 a0 a1 a2 a3 =>
          Trie4.casesOn b false
            (fun v2 b0 b1 b2 b3 =>
              optClauseBeq v1 v2 && ClauseDB.beq f a0 b0 && ClauseDB.beq f a1 b1 &&
                ClauseDB.beq f a2 b2 && ClauseDB.beq f a3 b3)) := rfl

theorem ClauseDB.eq_of_beq (fuel : Nat) {a b : ClauseDB}
    (h : ClauseDB.beq fuel a b = true) : a = b := by
  induction fuel generalizing a b with
  | zero =>
    rw [ClauseDB.beq_zero] at h
    cases a <;> cases b <;> cases h <;> rfl
  | succ f ih =>
    rw [ClauseDB.beq_succ] at h
    cases a with
    | empty =>
      cases b with
      | empty => rfl
      | node _ _ _ _ _ => cases h
    | node v1 a0 a1 a2 a3 =>
      cases b with
      | empty => cases h
      | node v2 b0 b1 b2 b3 =>
        dsimp at h
        rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
        rcases h with ⟨⟨⟨⟨hv, h0⟩, h1⟩, h2⟩, h3⟩
        rw [optClauseBeq_eq hv, ih h0, ih h1, ih h2, ih h3]

theorem dbSound_of_beq (fb fg : Nat) {F : CNF} {a b : ClauseDB}
    (hbeq : ClauseDB.beq fb a b = true) (hb : DBSound fg F b) : DBSound fg F a := by
  rw [ClauseDB.eq_of_beq fb hbeq]
  exact hb

theorem mem_of_isSubseq {sup sub : CNF} (h : isSubseq sup sub = true) :
    ∀ c ∈ sub, c ∈ sup := by
  induction sup generalizing sub with
  | nil =>
    cases sub with
    | nil => intro _ hc; cases hc
    | cons _ _ => cases h
  | cons y ys ih =>
    cases sub with
    | nil => intro _ hc; cases hc
    | cons x xs =>
      unfold isSubseq at h
      cases hb : clauseBeq x y <;> rw [hb] at h <;> dsimp at h
      · intro c hc
        exact List.mem_cons_of_mem y (ih h c hc)
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hxs
        · rw [clauseBeq_eq hb]; exact List.mem_cons_self
        · exact List.mem_cons_of_mem y (ih h c hxs)

theorem entails_of_mem {F : CNF} {c : Clause} (hc : c ∈ F) : Entails F c :=
  fun _ hF => hF c hc

theorem dbSound_ofOptList {fb fg : Nat} {F : CNF} {xs : List (Option Clause)}
    (hxs : ∀ c, some c ∈ xs → Entails F c) :
    DBSound fg F (Trie4.ofOptList fb xs) :=
  fun _ c h => hxs c (Trie4.get_ofOptList_mem fb fg xs _ c h)

theorem dbSound_of_optConcat {fb fg : Nat} {F : CNF} {ls : List CNF} {pfx : List (Option Clause)}
    (hpfx : ∀ c, some c ∈ pfx → Entails F c)
    (hls : ∀ g ∈ ls, ∀ c ∈ g, Entails F c)
    {db : ClauseDB}
    (hbeq : ClauseDB.beq (fb + 2) db (Trie4.ofOptList fb (pfx ++ ls.flatten.map some)) = true) :
    DBSound fg F db := by
  refine dbSound_of_beq (fb + 2) fg hbeq (dbSound_ofOptList ?_)
  intro c hc
  rcases List.mem_append.mp hc with h1 | h2
  · exact hpfx c h1
  · rw [List.mem_map] at h2
    rcases h2 with ⟨c', hc', heq⟩
    cases heq
    rw [List.mem_flatten] at hc'
    rcases hc' with ⟨g, hg, hcg⟩
    exact hls g hg c hcg

theorem dbSound_node {f : Nat} {F : CNF} {v : Option Clause} {c0 c1 c2 c3 : ClauseDB}
    (hv : ∀ c, v = some c → Entails F c)
    (h0 : DBSound f F c0) (h1 : DBSound f F c1)
    (h2 : DBSound f F c2) (h3 : DBSound f F c3) :
    DBSound (f + 1) F (.node v c0 c1 c2 c3) := by
  intro id c hget
  rw [Trie4.get_succ] at hget
  dsimp at hget
  cases hk0 : Nat.beq id 0 <;> rw [hk0] at hget <;> dsimp at hget
  · cases hble : Nat.ble (Nat.mod id 4) 1 <;> rw [hble] at hget <;> dsimp at hget
    · cases hr2 : Nat.beq (Nat.mod id 4) 2 <;> rw [hr2] at hget <;> dsimp at hget
      · exact h3 _ _ hget
      · exact h2 _ _ hget
    · cases hr0 : Nat.beq (Nat.mod id 4) 0 <;> rw [hr0] at hget <;> dsimp at hget
      · exact h1 _ _ hget
      · exact h0 _ _ hget
  · exact hv c hget

theorem dbSound_insertShard (m r : Nat) {fg fs : Nat} {F : CNF} {db : ClauseDB}
    {cs : List (Nat × Clause)} (hdb : DBSound fg F db) (hcs : ∀ p ∈ cs, Entails F p.2) :
    DBSound fg F (ClauseDB.insertShard m r fs db cs) := by
  induction cs generalizing db with
  | nil => exact hdb
  | cons p rest ih =>
    rcases p with ⟨id, c⟩
    unfold ClauseDB.insertShard
    cases hb : Bool.and (!(Nat.beq id 0)) (Nat.beq (Nat.mod id m) r) <;> dsimp
    · exact ih hdb (fun q hq => hcs q (List.mem_cons_of_mem (id, c) hq))
    · refine ih (dbSound_set hdb (hcs (id, c) List.mem_cons_self)) ?_
      intro q hq
      exact hcs q (List.mem_cons_of_mem (id, c) hq)

/-! ### Group G — M5 Optimizations (O1 Core DB, O2 Separated `adds_j`, O3 `ClauseDB.isSubset`) -/

theorem dbSound_of_core_entails (fuel : Nat) (F core : CNF)
    (hc : ∀ c ∈ core, Entails F c) :
    DBSound fuel F (ClauseDB.ofCNF fuel core) := by
  apply dbSound_ofOptList
  intro c hm
  rcases List.mem_cons.mp hm with hnone | hmap
  · cases hnone
  · rw [List.mem_map] at hmap
    rcases hmap with ⟨c', hc', heq⟩
    cases heq
    exact hc c hc'

theorem dbSound_of_core (fuel : Nat) (F core : CNF)
    (hsub : isSubseq F core = true) :
    DBSound fuel F (ClauseDB.ofCNF fuel core) :=
  dbSound_of_core_entails fuel F core (fun c hc => entails_of_mem (mem_of_isSubseq hsub c hc))

theorem checkCNFShard_len {F core : CNF} {n : Nat} {chkHd : Bool} {hd : Clause} {chkTl : Bool} {tl : Clause}
    (h : checkCNFShard F core n chkHd hd chkTl tl = true) : F.length = n := by
  unfold checkCNFShard at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
  exact Nat.eq_of_beq_eq_true h.1.1.1

theorem checkCNFShard_head {F core : CNF} {n : Nat} {hd : Clause} {chkTl : Bool} {tl : Clause}
    (h : checkCNFShard F core n true hd chkTl tl = true) : F.head? = some hd := by
  unfold checkCNFShard at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
  exact optClauseBeq_eq h.1.1.2

theorem checkCNFShard_last {F core : CNF} {n : Nat} {chkHd : Bool} {hd : Clause} {tl : Clause}
    (h : checkCNFShard F core n chkHd hd true tl = true) : F.getLast? = some tl := by
  unfold checkCNFShard at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
  exact optClauseBeq_eq h.1.2

theorem checkCNFShard_sub {F core : CNF} {n : Nat} {chkHd : Bool} {hd : Clause} {chkTl : Bool} {tl : Clause}
    (h : checkCNFShard F core n chkHd hd chkTl tl = true) : isSubseq F core = true := by
  unfold checkCNFShard at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
  exact h.2

theorem addsEq_eq {a b : List (Nat × Clause)} (h : addsEq a b = true) : a = b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons _ _ => cases h
  | cons p1 r1 ih =>
    cases b with
    | nil => cases h
    | cons p2 r2 =>
      rcases p1 with ⟨id1, c1⟩
      rcases p2 with ⟨id2, c2⟩
      unfold addsEq at h
      cases hid : Nat.beq id1 id2 <;> rw [hid] at h <;> dsimp at h
      · cases h
      · cases hc : clauseBeq c1 c2 <;> rw [hc] at h <;> dsimp at h
        · cases h
        · rw [Nat.eq_of_beq_eq_true hid, clauseBeq_eq hc, ih h]

theorem checkChunkAdds_sound (fuel : Nat) (F : CNF) (db : ClauseDB) (P : Proof)
    (A : List (Nat × Clause)) (hdb : DBSound fuel F db)
    (hok : checkChunkAdds fuel db P A = true) :
    ∀ q ∈ A, Entails F q.2 := by
  unfold checkChunkAdds at hok
  rw [Bool.and_eq_true] at hok
  rcases hok with ⟨hchk, heq⟩
  rw [← addsEq_eq heq]
  exact checkChunk_sound fuel F db P hdb hchk

theorem optClauseSubset_some {a b : Option Clause} {c : Clause}
    (hs : optClauseSubset a b = true) (ha : a = some c) : b = some c := by
  subst ha
  cases b with
  | none => cases hs
  | some c' =>
    unfold optClauseSubset at hs
    rw [clauseBeq_eq hs]

private theorem ClauseDB.isSubset_zero (sub sup : ClauseDB) :
    ClauseDB.isSubset 0 sub sup =
      Trie4.casesOn sub true (fun v1 _ _ _ _ =>
        Trie4.casesOn sup (optClauseSubset v1 none) fun v2 _ _ _ _ =>
          optClauseSubset v1 v2) := rfl

private theorem ClauseDB.isSubset_succ (f : Nat) (sub sup : ClauseDB) :
    ClauseDB.isSubset (f + 1) sub sup =
      Trie4.casesOn sub true (fun v1 a0 a1 a2 a3 =>
        Trie4.casesOn sup false fun v2 b0 b1 b2 b3 =>
          optClauseSubset v1 v2 && ClauseDB.isSubset f a0 b0 && ClauseDB.isSubset f a1 b1 &&
            ClauseDB.isSubset f a2 b2 && ClauseDB.isSubset f a3 b3) := rfl

theorem Trie4.get_isSubset_eq (fuel : Nat) (sub sup : ClauseDB) (k : Nat) (c : Clause)
    (hsub : ClauseDB.isSubset fuel sub sup = true)
    (hget : Trie4.get fuel sub k = some c) :
    Trie4.get fuel sup k = some c := by
  induction fuel generalizing sub sup k with
  | zero =>
    rw [Trie4.get_zero] at hget ⊢
    rw [ClauseDB.isSubset_zero] at hsub
    cases hk : Nat.beq k 0 <;> rw [hk] at hget <;> dsimp at hget ⊢
    · cases hget
    · cases sub with
      | empty => cases hget
      | node v1 _ _ _ _ =>
        dsimp at hget hsub
        cases sup with
        | empty =>
          dsimp at hsub
          have := optClauseSubset_some hsub hget
          cases this
        | node v2 _ _ _ _ =>
          dsimp at hsub ⊢
          exact optClauseSubset_some hsub hget
  | succ f ih =>
    rw [Trie4.get_succ] at hget ⊢
    rw [ClauseDB.isSubset_succ] at hsub
    cases sub with
    | empty => cases hget
    | node v1 a0 a1 a2 a3 =>
      dsimp at hget hsub
      cases sup with
      | empty => cases hsub
      | node v2 b0 b1 b2 b3 =>
        dsimp at hsub ⊢
        rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hsub
        rcases hsub with ⟨⟨⟨⟨hv, h0⟩, h1⟩, h2⟩, h3⟩
        cases hk : Nat.beq k 0 <;> rw [hk] at hget <;> dsimp at hget ⊢
        · rcases mod4_cases k with hk4 | hk4 | hk4 | hk4
          · rw [pick4_0 (h := hk4)] at hget ⊢; exact ih a0 b0 (Nat.div k 4) h0 hget
          · rw [pick4_1 (h := hk4)] at hget ⊢; exact ih a1 b1 (Nat.div k 4) h1 hget
          · rw [pick4_2 (h := hk4)] at hget ⊢; exact ih a2 b2 (Nat.div k 4) h2 hget
          · rw [pick4_3 (h := hk4)] at hget ⊢; exact ih a3 b3 (Nat.div k 4) h3 hget
        · exact optClauseSubset_some hv hget

theorem dbSound_of_isSubset (fuel : Nat) {F : CNF} {sub sup : ClauseDB}
    (hsub : ClauseDB.isSubset fuel sub sup = true)
    (hsup : DBSound fuel F sup) : DBSound fuel F sub :=
  fun id c hget => hsup id c (Trie4.get_isSubset_eq fuel sub sup id c hsub hget)

end LRATK2

#print axioms LRATK2.check_sound
#print axioms LRATK2.checkChunk_sound
#print axioms LRATK2.checkChunkAdds_sound
#print axioms LRATK2.checkFinal_sound
#print axioms LRATK2.dbSound_of_core
#print axioms LRATK2.dbSound_of_core_entails
#print axioms LRATK2.dbSound_of_optConcat
#print axioms LRATK2.dbSound_node
#print axioms LRATK2.dbSound_insertShard
#print axioms LRATK2.dbSound_of_isSubset
