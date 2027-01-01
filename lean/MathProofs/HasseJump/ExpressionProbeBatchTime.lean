import MathProofs.HasseJump.ExpressionProbeBatch
import MathProofs.HasseJump.ExpressionExteriorAll

/-! # Time and output cost of a terminal batch

The padding accounts for all masks, including calls discarded by the
balance check. Intermediate size estimates apply also to repeated
or out-of-range terminal names and arbitrary triples returned by the service.
-/

namespace HasseJump.Clique.Search.Probe.Numeric
open HasseTreedepth Param Slots.Syntax
open Cuts.Numeric (Masks takeIn takeOut)
open Frontier.Transfer (pts_member)

theorem masks_length (t : List ℕ) : (masks t).length = 2^t.length := by
  induction t using List.reverseRecOn with
  | nil => rfl
  | append_singleton t x ih =>
    have step : masks (t ++ [x]) = extend (masks t) x := by rw [masks,List.foldl_append] <;> rfl
    rw [step,extend,List.length_append,List.length_map,ih,List.length_append,
      List.length_singleton,pow_succ]
    omega

private theorem mask_size (t : List ℕ) (w : List ℕ) (m : w ∈ masks t) :
    csize w ≤ csize t := by
  induction t using List.reverseRecOn generalizing w with
  | nil =>
    simp [masks] at m
    rw [m]
  | append_singleton t x ih =>
    have step : masks (t ++ [x]) = extend (masks t) x := by rw [masks,List.foldl_append] <;> rfl
    have size := csize_append t [x]
    rw [step,extend,List.mem_append] at m
    rcases m with old | fresh
    · have h := ih w old
      have lower := one_le_csize [x]
      omega
    · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp fresh
      have h := ih v hv
      have add := csize_append v [x]
      omega

private theorem masks_size (t : List ℕ) :
    csize (masks t) ≤ 2^t.length * (csize t + 1) + 1 := by
  have h := sum_map_le_of_mem (mask_size t)
  rw [csize_list,masks_length,Nat.mul_add,mul_one]
  rw [masks_length] at h
  exact Nat.succ_le_succ (Nat.add_le_add_right h _)

variable {A : Type} [Code A] {M : CostModel} {T W : A → List ℕ}

theorem pts_masks (t : PTS M T) (power : PolyIn (fun a => 2^(T a).length) csize) :
    PTS M fun a => masks (T a) := by
  have op : PTS M fun q : Unit × Masks × ℕ => extend q.2.1 q.2.2 :=
    PTS.append' PTS.snd.fst'
      (PTS.map₂ (F := fun (q : Unit × Masks × ℕ) (w : List ℕ) => w ++ [q.2.2]) PTS.snd.fst'
        (PTS.append' PTS.snd (PTS.cons' PTS.fst.snd'.snd' (PTS.const []))))
  refine pts_foldl_gen op (PTS.const ()) (PTS.const [[]]) t
    ((power.mul (t.2.add (PolyIn.const 1))).add (PolyIn.const 1)) ?_
  intro a i _
  have le : csize ((T a).take i) ≤ csize (T a) := by
    have h := csize_append ((T a).take i) ((T a).drop i)
    rw [List.take_append_drop] at h
    have := one_le_csize ((T a).drop i)
    omega
  refine (masks_size ((T a).take i)).trans ?_
  rw [List.length_take]
  exact Nat.add_le_add_right (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide)
    (min_le_right _ _)) (Nat.add_le_add_right le _)) _

theorem pts_takeIn (t : PTS M T) (w : PTS M W) : PTS M fun a => takeIn (T a) (W a) :=
  PTS.filter₂ (P := fun a i => decide (i ∈ W a)) t (pts_member (pts_up w) PTS.snd)

theorem pts_takeOut (t : PTS M T) (w : PTS M W) : PTS M fun a => takeOut (T a) (W a) :=
  PTS.filter₂ (P := fun a i => !decide (i ∈ W a)) t (pts_member (pts_up w) PTS.snd).not'

private theorem pts_accepts {X : A → Raw} (t : PTS M T) (x : PTS M X) :
    PTS M fun a => accepts (T a) (X a) := by
  have bound := (PTS.const 2).mul (PTS.length' t)
  have l := (PTS.const 3).mul (PTS.length' (pts_takeIn t x.fst'))
  have r := (PTS.const 3).mul (PTS.length' (pts_takeOut t x.fst'))
  exact (PTS.le' l bound).and' (PTS.le' r bound)

private theorem pts_price : PTS M price := by
  have l : PTS M fun a : Raw => a.2.1.length := PTS.length' PTS.snd.fst'
  have r : PTS M fun a : Raw => a.2.2.length := PTS.length' PTS.snd.snd'
  refine (PTS.cond' (PTS.le' l r) r l).of_eq fun a => ?_
  by_cases le : a.2.1.length ≤ a.2.2.length <;> simp [price,max_def,le]

private theorem fold_size (xs : List Raw) (d : ℕ) (h : ∀ x ∈ xs, csize x ≤ d)
    (seed : Raw) (fit : csize seed ≤ d) : csize (xs.foldl prefer seed) ≤ d := by
  induction xs generalizing seed with
  | nil => exact fit
  | cons x xs ih =>
    rw [List.foldl_cons]
    refine ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) _ ?_
    unfold prefer
    cases decide (price seed ≤ price x) with
    | false => exact h _ List.mem_cons_self
    | true => exact fit

private theorem pts_winner : PTS M winner := by
  have l : PTS M fun q : Unit × Raw × Raw => q.2.1 := PTS.snd.fst'
  have r : PTS M fun q : Unit × Raw × Raw => q.2.2 := PTS.snd.snd'
  have op : PTS M fun q : Unit × Raw × Raw => prefer q.2.1 q.2.2 :=
    PTS.cond' (PTS.le' (l.comp pts_price) (r.comp pts_price)) l r
  have first : PTS M fun xs : List Raw => xs.getD 0 ([],[],[]) :=
    PTS.getD' PTS.ident (PTS.const 0) _
  refine pts_foldl_gen op (PTS.const ()) first PTS.ident (first.2.add PolyIn.self) ?_
  intro xs i _
  refine fold_size (xs.take i) _ ?_ _ (Nat.le_add_right _ _)
  intro x hx
  exact (csize_le_of_mem (List.mem_of_mem_take hx)).trans (Nat.le_add_left _ _)

variable {f : Service}

theorem pts_chooseCut {Q : A → Poset × List ℕ} (cost : PTS M f) (q : PTS M Q)
    (power : PolyIn (fun a => 2^(Q a).2.length) csize) :
    PTS M fun a => chooseCut f (Q a) := by
  have rows := pts_masks q.snd' power
  have values := PTS.map₂ (F := fun a w => f ((Q a).1,(Q a).2,takeIn (Q a).2 w)) rows
    (((pts_up q.fst').pair ((pts_up q.snd').pair (pts_takeIn (pts_up q.snd') PTS.snd))).comp cost)
  have valid := PTS.filter₂ (P := fun a => accepts (Q a).2) values
    (pts_accepts (pts_up q.snd') PTS.snd)
  exact valid.comp pts_winner

theorem chooseCut_time (cost : PTS M f) :
    Within M (fun q : Poset × List ℕ => 2^q.2.length + csize q) (chooseCut f) := by
  let Q := Poset × List ℕ
  let Pad := Frontier.PowerPad (fun _ : Q => 2) (fun q => q.2.length)
  have v : PTS M fun x : Pad => x.val := PTS.ident.recode fun _ => rfl
  have padded : PTS M fun x : Pad => chooseCut f x.val.1 :=
    pts_chooseCut cost v.fst' (v.snd'.2.mono fun x =>
      x.property.trans (by rw [csize_nat]; exact Nat.le_succ _))
  refine ⟨Frontier.unpadPower (f := chooseCut f) (PTS.const 2) (PTS.length' PTS.snd) padded,?_⟩
  let pack : Q → Pad := fun q => ⟨(q,2^q.2.length),le_rfl⟩
  apply PolyIn.comp (f := pack) padded.2
  refine (PolyIn.self.add (PolyIn.const 2)).mono fun q => ?_
  change csize (q,2^q.2.length) ≤ 2^q.2.length + csize q + 2
  rw [csize_prod,csize_nat]
  omega

end HasseJump.Clique.Search.Probe.Numeric
