import MathProofs.TomarPencil.Allowances
import MathProofs.TomarPencil.Outline

/-! Assign names, rejecting a repeated group in a cell or an inversion
on the diagonal. The resulting number is the panel incidence matrix. -/
namespace TomarPencil.Tiles
open Columns Ledger

abbrev Paint := Cell × ℕ

def encode : List Paint → ℕ
  | [] => 0
  | (z,m)::l => (m <<< (9*z.val)) ||| encode l

def earlier (m n : ℕ) : Bool :=
  !((m.testBit 4 && n.testBit 0) || (m.testBit 8 && n.testBit 0) || (m.testBit 8 && n.testBit 4))

def compatible (x z : Cell) (m : ℕ) (a : Paint) :=
  (z.val/3 != a.1.val/3 || m &&& a.2 == 0) &&
  (x == z || x == a.1 || (if z < a.1 then earlier m a.2 else earlier a.2 m))

def assign (T : Index) (x : Cell) (d : Cell → Pair) :
    List ℕ → List Pair → List Cell → List Paint → Bool
  | [], _, _, seen => T.finds (encode seen)
  | _::_, [], _, _ => false
  | m::ms, a::as, left, seen => left.all fun z =>
    if d z == a && seen.all (compatible x z m) then
      assign T x d ms as (left.erase z) ((z,m)::seen)
    else true

def checkLayout (T : Index) (u : Profile) (p q : Fin 3) (x : Cell) (t : List ℕ) :=
  let ms := fill t
  (sequences u p q x).all fun w =>
    if allowed ms (w.map Prod.snd) then assign T x (digitsAt u p q) ms w nine [] else true

def checks (T : Index) (u : Profile) (p q : Fin 3) (x : Cell) :=
  (layouts (pile u p 0).length).all (checkLayout T u p q x)

theorem assigned {f : Cell → ℕ} {d : Cell → Pair} {T : Index} {x : Cell}
    (h : ∀ z y, z ≠ y → compatible x z (f z) (y,f y) = true)
    {l left done : List Cell} (per : l.Perm left) (all : (done ++ l).Perm nine)
    (test : assign T x d (l.map f) (l.map d) left (done.map fun z => (z,f z)) = true) :
    ∃ r, List.Perm r nine ∧ encode (r.map fun z => (z,f z)) ∈ T.items := by
  induction l generalizing left done with
  | nil =>
    rw [List.append_nil] at all
    exact ⟨done,all,Index.found test⟩
  | cons z l ih =>
    have i := per.mem_iff.mp (List.mem_cons_self ..)
    have v : ((z::done) ++ l).Perm nine := by
      rw [List.cons_append]
      exact (List.perm_middle (a := z) (l₁ := done) (l₂ := l)).symm.trans all
    have nd := (List.nodup_cons.mp (v.symm.nodup nine_nd)).1
    have ok : (done.map fun y => (y,f y)).all (compatible x z (f z)) = true := by
      apply List.all_eq_true.mpr
      intro w hw
      obtain ⟨y,b,rfl⟩ := List.mem_map.mp hw
      exact h _ _ (fun e => nd (List.mem_append.mpr (Or.inl (e.symm ▸ b))))
    rw [List.map_cons,List.map_cons,assign,List.all_eq_true] at test
    have a := test z i
    simp only [beq_self_eq_true,ok,Bool.and_self,ite_true] at a
    exact ih (per.trans (List.perm_cons_erase i)).cons_inv v a

theorem encoded {f : Cell → ℕ} (small : ∀ z, f z < 512) (r : List Cell) (i z : Cell) :
    (encode (r.map fun y => (y,f y))).testBit (9*z.val+i.val) = true ↔
      z ∈ r ∧ (f z).testBit i.val = true := by
  induction r with
  | nil => simp [encode]
  | cons y r ih =>
    rw [List.map_cons,encode,Nat.testBit_or,Bool.or_eq_true,ih,Nat.testBit_shiftLeft,
      Bool.and_eq_true,decide_eq_true_eq,List.mem_cons]
    rcases lt_trichotomy z y with e|e|e
    · change z.val < y.val at e
      have t : ¬ 9*y.val ≤ 9*z.val+i.val := by omega
      simp [t,show z ≠ y from fun h => e.ne (congrArg Fin.val h)]
    · subst y
      rw [Nat.add_sub_cancel_left]
      simp
    change y.val < z.val at e
    have t : (f y).testBit (9*z.val+i.val-9*y.val) = false :=
      Nat.testBit_lt_two_pow ((small _).trans_le (show 512 ≤ 2^(9*z.val+i.val-9*y.val) from
        Nat.pow_le_pow_right (by decide : 0 < 2) (show 9 ≤ 9*z.val+i.val-9*y.val by omega)))
    simp [t,show z ≠ y from fun h => e.ne.symm (congrArg Fin.val h)]

def plain (n : ℕ) : Panel := ⟨n,0,0⟩

theorem plain_bit (n : ℕ) (i z : Cell) :
    (plain n).has i z = n.testBit (9*z.val+i.val) := by
  unfold Panel.has Panel.positions plain
  rw [show 512 = 2^9 by decide,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
  simp [i.isLt,Nat.add_comm]

end TomarPencil.Tiles
