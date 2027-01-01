import MathProofs.DyadicRank.MomentRates

/-! Accumulate the two oriented charges on each nonempty node.
No rank estimate or exponent is supplied to the traversal. -/
noncomputable section
namespace DyadicRank.MomentGrid
open Hier
variable {V I : Type} [DecidableEq V] {n B q R : ℕ}

def visit (n B : ℕ) (diag : Bool) (ks : List I) (u v : V → ZMod q) :
    (d : ℕ) → List V → (I → Store V (ZMod q) d) → ZMod q × ℕ
  | 0, vs, a =>
    let z := leafT diag ks u v (fun i x y => a i x y) vs.toFinset
    (z.val,z.ops*opColumns B)
  | d+1, vs, a =>
    if vs.length = 0 then (0,0) else
    let l := left vs
    let r := right vs
    let x := visit n B diag ks u v d l (fun i => (a i).ll)
    let y := visit n B diag ks u v d r (fun i => (a i).rr)
    let f := cross n B l.toFinset r.toFinset u v (ks.map fun i => (a i).lr)
    let g := cross n B r.toFinset l.toFinset u v (ks.map fun i => (a i).rl)
    (x.1+y.1+f.1+g.1,x.2+y.2+f.2+g.2+3*opColumns B)

private theorem shores_le (vs : List V) :
    (left vs).toFinset.card + (right vs).toFinset.card ≤ vs.length :=
  (Nat.add_le_add (List.toFinset_card_le _) (List.toFinset_card_le _)).trans_eq
    (by rw [← List.length_append,join])

theorem visit_ok [Fact q.Prime] (hq : q ≤ 2^B) (hl : searchLimit (n+18) ≤ 2^B)
    (diag : Bool) (ks : List I) (u v : V → ZMod q) (d : ℕ)
    (vs : List V) (a : I → Store V (ZMod q) d) (hs : vs.length ≤ n) :
    (visit n B diag ks u v d vs a).1 = count 1 diag ks u v d vs a := by
  induction d generalizing vs with
  | zero => simp only [visit,count,leafT_val,rect]
  | succ d ih =>
    rw [visit]
    split
    next h =>
      simp only [← countT_val,countT,ite_eq_left h]
    next =>
      have he : (left vs).length + (right vs).length = vs.length := by
        rw [← List.length_append,join]
      have hu := (shores_le vs).trans hs
      have hv := hu
      rw [Nat.add_comm] at hv
      have hx := ih (left vs) (fun i => (a i).ll) (by omega)
      have hy := ih (right vs) (fun i => (a i).rr) (by omega)
      have hf := cross_ok hq hl _ _ u v (ks.map fun i => (a i).lr) hu
      have hg := cross_ok hq hl _ _ u v (ks.map fun i => (a i).rl) hv
      rw [count]
      simp only [hx,hy,hf,hg,rectangle_eq]

theorem visit_le (n B : ℕ) (diag : Bool) (ks : List I) (u v : V → ZMod q)
    (d : ℕ) (vs : List V) (a : I → Store V (ZMod q) d) (hr : 1 ≤ R)
    (hd : vs.length ≤ 2^d) (ha : ∀ i ∈ ks, Fits R d (a i)) :
    ((visit n B diag ks u v d vs a).2 : ℝ) ≤
      vs.length * traversalRate d ks.length R w * rate B := by
  induction d generalizing vs with
  | zero =>
    rw [pow_zero] at hd
    have hc := List.toFinset_card_le vs
    have he := leafT_ops_le diag ks u v (fun i x y => a i x y) vs.toFinset
    have hu : vs.toFinset.card * vs.toFinset.card ≤ vs.length := by
      simpa only [mul_one] using Nat.mul_le_mul hc (hc.trans hd)
    have ht := he.trans (Nat.mul_le_mul_right _ hu)
    simp only [visit,Nat.cast_mul,traversalRate,Nat.cast_zero,zero_mul,add_zero]
    refine mul_le_mul ?_ (op_le B) (by positivity) (by positivity)
    exact_mod_cast ht
  | succ d ih =>
    rw [visit]
    split
    next h => simp [h]
    next h =>
      rw [pow_succ] at hd
      have h₁ : (left vs).length ≤ 2^d := by simp only [left,List.length_take]; omega
      have h₂ : (right vs).length ≤ 2^d := by simp only [right,List.length_drop]; omega
      have hx := ih _ (fun i => (a i).ll) h₁ (fun i hi => (ha i hi).2.2.1)
      have hy := ih _ (fun i => (a i).rr) h₂ (fun i hi => (ha i hi).2.2.2)
      have ht := shores_le vs
      have hf := cross_le n B _ _ u v (ks.map fun i => (a i).lr) hr
        (fun z hz => by obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hz; exact (ha i hi).1) ht
      rw [Nat.add_comm] at ht
      have hg := cross_le n B _ _ u v (ks.map fun i => (a i).rl) hr
        (fun z hz => by obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hz; exact (ha i hi).2.1) ht
      rw [List.length_map] at hf hg
      have hs : (1:ℝ) ≤ vs.length := by exact_mod_cast (show 1 ≤ vs.length from Nat.pos_of_ne_zero h)
      have h3 : ((3 * opColumns B : ℕ) : ℝ) ≤ 3 * vs.length * rate B := by
        rw [Nat.cast_mul,Nat.cast_ofNat]
        exact mul_le_mul (le_mul_of_one_le_right (by norm_num) hs)
          (op_le B) (by positivity) (by positivity)
      have hlen : ((left vs).length : ℝ) + (right vs).length = vs.length := by
        rw [← Nat.cast_add,← List.length_append,join]
      have hxy := add_le_add hx hy
      rw [← add_mul,← add_mul,hlen] at hxy
      simp only [Nat.cast_add]
      refine (add_le_add (add_le_add (add_le_add hxy hf) hg) h3).trans_eq ?_
      unfold traversalRate
      push_cast
      ring

end DyadicRank.MomentGrid
