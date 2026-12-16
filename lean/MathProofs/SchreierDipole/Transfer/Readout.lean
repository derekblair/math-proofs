import MathProofs.SchreierDipole.Transfer.NormalTwoDescent
import MathProofs.SchreierDipole.Cosets

namespace SchreierDipole
namespace Transfer
open MetabelianSchreier FiberDyadicLaps TwoShoreAction

inductive Label | stay | east | north
  deriving DecidableEq, Inhabited

variable {G : Type*} [Group G] (H : Subgroup G) (x y : G)

def marks : Label → G
  | .stay => 1
  | .east => x
  | .north => y

abbrev both := RC H ⊕ RC H

def encode : Vertex (Coset H) ≃ both H where
  toFun u := if u.1 then .inr u.2 else .inl u.2
  invFun := Sum.elim (fun a => (false,a)) (fun a => (true,a))
  left_inv := by rintro ⟨_ | _, a⟩ <;> rfl
  right_inv := by rintro (a | a) <;> rfl

def jump (c : Label) := matchPerm (rightPerm H (marks x y c))

theorem proper_iff : Proper H x y ↔ ProperMarks H (marks x y) := by
  constructor
  · intro hp a b u he
    obtain ⟨e, n, d⟩ := hp u
    change u ≠ right H x u at e
    change u ≠ right H y u at n
    change right H x u ≠ right H y u at d
    cases a <;> cases b <;> simp only [marks, right_one] at he ⊢ <;> grind
  · intro h u
    refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩
    · exact Label.noConfusion (h .stay .east u ((right_one H u).trans e))
    · exact Label.noConfusion (h .stay .north u ((right_one H u).trans e))
    · exact Label.noConfusion (h .east .north u e)

theorem labelled (u v : Vertex (Coset H)) :
    Edge H x y u v ↔ ∃ c, jump H x y c (encode H u) = encode H v := by
  have f (a b : Coset H) : Edge H x y (false, a) (true, b) ↔
      ∃ c, jump H x y c (.inl a) = .inr b := by
    change (a = b ∨ right H x a = b ∨ right H y a = b) ↔
      ∃ c, (Sum.inr (right H (marks x y c) a) : both H) = .inr b
    simp only [Sum.inr.injEq]
    constructor
    · rintro (e | e | e)
      · exact ⟨.stay, (right_one H a).trans e⟩
      · exact ⟨.east, e⟩
      · exact ⟨.north, e⟩
    · rintro ⟨_ | _ | _, e⟩
      · exact .inl ((right_one H a).symm.trans e)
      · exact .inr (.inl e)
      · exact .inr (.inr e)
  rcases u with ⟨_ | _, a⟩ <;> rcases v with ⟨_ | _, b⟩
  · exact iff_of_false id (by rintro ⟨c, he⟩; cases he)
  · exact f a b
  · change Edge H x y (false, b) (true, a) ↔
      ∃ c, jump H x y c (.inr a) = .inl b
    rw [f]
    exact exists_congr fun c => (jump H x y c).eq_symm_apply.symm.trans eq_comm
  · exact iff_of_false id (by rintro ⟨c, he⟩; cases he)

theorem pushed (a : Label) (cs : ℕ → Label) (n : ℕ) (v : both H) :
    markedPrefix (jump H x y) (Nat.casesOn · a cs) (n+1) v =
      markedPrefix (jump H x y) cs n (jump H x y a v) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [markedPrefix, Equiv.Perm.mul_apply, ih, markedPrefix, Equiv.Perm.mul_apply]

theorem record {u v l} (hw : Walk (Edge H x y) u l v) :
    ∃ cs : ℕ → Label,
      markedPrefix (jump H x y) cs l.length (encode H u) = encode H v ∧
      ∀ (i : ℕ) (hi : i < l.length),
        markedPrefix (jump H x y) cs i (encode H u) = encode H l[i] := by
  induction hw with
  | nil u => exact ⟨fun _ => .stay, rfl, fun i hi => by simp at hi⟩
  | @cons u v z l he _ ih =>
    obtain ⟨a, ha⟩ := (labelled H x y _ _).mp he
    obtain ⟨cs, hend, ht⟩ := ih
    refine ⟨(Nat.casesOn · a cs), ?_, ?_⟩
    · rw [List.length_cons, pushed, ha, hend]
    · rintro (_ | i) hi
      · rfl
      · rw [pushed, ha]
        exact ht i (Nat.lt_of_succ_lt_succ hi)

theorem extend_walk {V : Type*} {E : V → V → Prop} {u v w l}
    (hw : Walk E u l v) (he : E v w) : Walk E u (l.concat v) w := by
  induction hw with
  | nil => exact .cons he (.nil _)
  | cons e _ ih => exact .cons e (ih he)

theorem from_left {n} (hn : 0 < n) (h : Simple (Edge H x y) n) :
    ∃ r l, Walk (Edge H x y) (false, mk H r) l (false, mk H r) ∧ l.Nodup ∧ l.length = n := by
  have aux (a : Coset H) : ∃ g, mk H g = a := Quotient.exists_rep a
  obtain ⟨⟨_ | _, a⟩, l, w, nd, hl⟩ := h
  · obtain ⟨r, rfl⟩ := aux a
    exact ⟨r,l,w,nd,hl⟩
  · cases w with
    | nil => simp at hl; omega
    | @cons _ v _ l e hw =>
      rcases v with ⟨_ | _, b⟩
      · obtain ⟨r, rfl⟩ := aux b
        exact ⟨r, _, extend_walk hw e, (List.nodup_concat _ _).mpr (List.nodup_cons.mp nd),
          by simpa using hl⟩
      · exact False.elim e

theorem tape (h : Dyadic (Edge H x y)) : MetabelianSchreier.Tape H (marks x y) := by
  obtain ⟨k, hk, hw⟩ := h
  obtain ⟨r, l, hw, hd, hl⟩ := from_left H x y (Nat.pow_pos (by decide)) hw
  obtain ⟨cs, he, hs⟩ := record H x y hw
  rw [hl] at he
  refine ⟨cs, r, k, by omega, by omega, he, ?_⟩
  intro i j hi hj eq
  rw [← hl] at hi hj
  have e := (encode H).injective ((hs i hi).symm.trans (eq.trans (hs j hj)))
  exact congrArg Fin.val ((List.nodup_iff_injective_get.mp hd)
    (show l.get ⟨i,hi⟩ = l.get ⟨j,hj⟩ from e))

theorem run_walk {V : Type*} {E : V → V → Prop} (p : ℕ → V) (n : ℕ)
    (step : ∀ i < n, E (p i) (p (i + 1))) :
    Walk E (p 0) ((List.range n).map p) (p n) := by
  induction n with
  | zero => exact .nil _
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, ← List.concat_eq_append]
    exact extend_walk (ih fun i hi => step i (by omega)) (step n (by omega))

theorem decode (h : HasMarkedDyadic H (marks x y)) : Dyadic (Edge H x y) := by
  obtain ⟨cs, k, m, hn, p, hi, he⟩ := h
  have hk : 2 ≤ k := by
    by_contra! a
    have : k = 0 ∨ k = 1 := by omega
    rcases this with rfl | rfl <;> contradiction
  let n := 2^k
  have hp : 0 < n := Nat.pow_pos (by decide)
  let idx (i : ℕ) : Fin n := ⟨i % n, Nat.mod_lt i hp⟩
  let u (i : ℕ) := (encode H).symm (p (idx i))
  have hadj (i : ℕ) (ih : i < n) : Edge H x y (u i) (u (i+1)) := by
    apply (labelled H x y _ _).mpr
    refine ⟨cs (i % m), ?_⟩
    simp only [u, Equiv.apply_symm_apply]
    have hit := he ⟨i,ih⟩
    have e : idx i = ⟨i,ih⟩ := Fin.ext (Nat.mod_eq_of_lt ih)
    rw [e]
    exact hit
  have hnd : ((List.range n).map u).Nodup := by
    apply List.Nodup.map_on _ List.nodup_range
    intro i hi' j hj' eq
    have e := hi _ _ ((encode H).symm.injective eq)
    have t := congrArg Fin.val e
    change i % n = j % n at t
    rwa [Nat.mod_eq_of_lt (List.mem_range.mp hi'), Nat.mod_eq_of_lt (List.mem_range.mp hj')] at t
  have hw := run_walk u n hadj
  have hc : u n = u 0 := by simp [u, idx]
  rw [hc] at hw
  exact ⟨k, hk, _, _, hw, hnd, by simp [n]⟩

end Transfer

/-- Lifting includes the case where two distinct projected labels coincide.
Only properness upstairs is required in that case. -/
theorem lift_normal_two {G : Type*} [Group G] (H N : Subgroup G) [N.Normal]
    [Finite (Coset H)] (x y : G) (hp : IsPGroup 2 N) (proper : Proper H x y)
    (base : Proper (H ⊔ N) x y → Dyadic (Edge (H ⊔ N) x y)) :
    Dyadic (Edge H x y) := by
  apply Transfer.decode
  apply Transfer.MetabelianSchreier.lift_tape N hp _ ((Transfer.proper_iff H x y).mp proper)
  by_cases h : Proper (H ⊔ N) x y
  · exact Transfer.tape _ _ _ (base h)
  · exact Transfer.MetabelianSchreier.collapsed_tape _ _ (mt (Transfer.proper_iff _ _ _).mpr h)

end SchreierDipole
