import MathProofs.HasseJump.BagLeafTraceMasks
import MathProofs.HasseJump.BagLeafCompact

/-! # Running the two incoming target readers from indexed subtree records

Zero denotes an absent slot. A live terminal with empty mask and zero
load still has a positive index. A unary step may repeat a fork or
advance through its first child if the second is the dummy terminal.
-/

namespace HasseJump.Frontier.Detour.Leaf.Port.Discovery.Numbered.Program.Local
open HasseTreedepth Param Interior

abbrev Pin := (ℕ × ℕ × Mask) × Bool × ℕ × ℕ × Bool

variable {n : ℕ} {s : Target n} {p x y : Slot n}

def code (s : Target n) (p : Slot n) := (slots s).idxOf p

def pin (s : Target n) : Slot n → Pin
  | none => ((0,0,[]),false,0,0,false)
  | some (.tip C i) => ((code s (some (.tip C i)),i,names C),false,0,0,false)
  | some (.fork C i a b) => ((code s (some (.fork C i a b)),i,names C),
      true,code s (some a),code s (some b),decide (b = .tip ∅ 0))

def live (u : Pin) := !(decide (u.1.1 = 0))

theorem pin_code (s : Target n) (p : Slot n) : (pin s p).1.1 = code s p := by
  cases p with
  | none => simp [pin,code,slots]
  | some z => cases z <;> rfl

theorem pin_load (s : Target n) (p : Slot n) : (pin s p).1.2.1 = load p := by
  cases p with
  | none => rfl
  | some z => cases z <;> rfl

theorem pin_live (s : Target n) (p : Slot n) : live (pin s p) = p.isSome := by
  rw [live,pin_code]
  cases p with
  | none => simp [code,slots]
  | some z =>
    have m : (none : Slot n) ∈ slots s := List.mem_cons_self
    have ne : code s (some z) ≠ 0 := by
      intro e
      have f : code s none = code s (some z) := by rw [e]; simp [code,slots]
      cases (List.idxOf_inj m).mp f
    simp [ne]

theorem code_eq (m : x ∈ slots s) (y : Slot n) :
    (pin s x).1.1 = (pin s y).1.1 ↔ x = y := by
  rw [pin_code,pin_code]
  exact List.idxOf_inj m

def advance (u z : Pin) :=
  decide (z.1.1 = u.1.1) || (decide (z.1.1 = u.2.2.1) && u.2.2.2.2)

def next (u v w : Pin) :=
  bif u.2.1 then
    bif live v then
      bif live w then decide (v.1.1 = u.2.2.1) && decide (w.1.1 = u.2.2.2.1)
      else advance u v
    else live w && advance u w
  else !(live v) && !(live w)

theorem advance_eq {C : Area n} {i : ℕ} {a b z : Target n} (m : some z ∈ slots s) :
    advance (pin s (some (.fork C i a b))) (pin s (some z)) = single C i a b z := by
  apply Bool.eq_iff_iff.mpr
  simp only [advance,pin_code]
  simp only [pin,single,Bool.or_eq_true,Bool.and_eq_true,
    decide_eq_true_eq,code,List.idxOf_inj m,Option.some.injEq]

theorem next_eq (p : Slot n) (mx : x ∈ slots s) (my : y ∈ slots s) :
    next (pin s p) (pin s x) (pin s y) = follows p x y := by
  unfold next
  rw [pin_live,pin_live]
  cases p with
  | none => cases x <;> cases y <;> rfl
  | some p =>
    cases p with
    | tip => cases x <;> cases y <;> rfl
    | fork C i a b =>
      cases x with
      | none =>
        cases y with
        | none => rfl
        | some => exact advance_eq my
      | some z =>
        cases y with
        | none => exact advance_eq mx
        | some w =>
          change (decide ((pin s (some z)).1.1 = code s (some a)) &&
            decide ((pin s (some w)).1.1 = code s (some b))) = decide (z = a ∧ w = b)
          apply Bool.eq_iff_iff.mpr
          simp only [pin_code,code,Bool.and_eq_true,decide_eq_true_eq,
            List.idxOf_inj mx,List.idxOf_inj my,Option.some.injEq]

def isActive (B S V : Mask) := !(sub (both V S) B)

theorem active_eq (B S : Area n) (v : Cell n) :
    isActive (names B) (names S) (names v.seen) = active B S v := by
  apply Bool.eq_iff_iff.mpr
  rw [isActive,Bool.not_eq_true',Bool.eq_false_iff,active,decide_eq_true_eq]
  exact not_congr (((lists_names v.seen).both (lists_names S)).sub (lists_names B))

def aligns (B S : Mask) (u : Pin) := !(live u) || agree u.1.2.2 (both B S)

theorem aligns_iff (B S : Area n) (s : Target n) (p : Slot n) :
    aligns (names B) (names S) (pin s p) = true ↔ ∀ z ∈ p.toList, z.mask = B ∩ S := by
  rw [aligns,pin_live]
  cases p with
  | none => simp
  | some z =>
    have e : (pin s (some z)).1.2.2 = names z.mask := by cases z <;> rfl
    simp [e,(lists_names z.mask).agree ((lists_names B).both (lists_names S))]

def sameBit (a b : Bool) := bif a then b else !b

theorem sameBit_iff (a b : Bool) : sameBit a b = true ↔ a = b := by
  cases a <;> cases b <;> decide

def incoming (B S V W : Mask) (u v w : Pin) :=
  sameBit (live v) (isActive B S V) && (sameBit (live w) (isActive B S W) &&
    (aligns B S u && next u v w))

theorem incoming_eq (B S : Area n) (get : Cell n → Slot n) (v x y : Cell n)
    (mx : get x ∈ slots s) (my : get y ∈ slots s) :
    incoming (names B) (names S) (names x.seen) (names y.seen)
      (pin s (get v)) (pin s (get x)) (pin s (get y)) = port B S get v x y := by
  apply Bool.eq_iff_iff.mpr
  simp only [incoming,Bool.and_eq_true,sameBit_iff,pin_live,active_eq,aligns_iff,
    next_eq _ mx my,port,decide_eq_true_eq]

variable {M : CostModel} {X : Type} [Code X] {u v w : X → Pin} {B S V W : X → Mask}

theorem pts_live (a : PTS M u) : PTS M fun q => live (u q) :=
  (PTS.eq' a.fst'.fst' (PTS.const 0)).not'

theorem pts_advance (a : PTS M u) (b : PTS M v) : PTS M fun q => advance (u q) (v q) :=
  (PTS.eq' b.fst'.fst' a.fst'.fst').or'
    ((PTS.eq' b.fst'.fst' a.snd'.snd'.fst').and' a.snd'.snd'.snd'.snd')

theorem pts_next (a : PTS M u) (b : PTS M v) (c : PTS M w) :
    PTS M fun q => next (u q) (v q) (w q) :=
  PTS.cond' a.snd'.fst' (PTS.cond' (pts_live b) (PTS.cond' (pts_live c)
    ((PTS.eq' b.fst'.fst' a.snd'.snd'.fst').and'
      (PTS.eq' c.fst'.fst' a.snd'.snd'.snd'.fst')) (pts_advance a b))
    ((pts_live c).and' (pts_advance a c))) ((pts_live b).not'.and' (pts_live c).not')

theorem pts_isActive (b : PTS M B) (s : PTS M S) (f : PTS M V) :
    PTS M fun q => isActive (B q) (S q) (V q) :=
  (pts_sub (pts_both f s) b).not'

theorem pts_sameBit {i j : X → Bool} (p : PTS M i) (q : PTS M j) :
    PTS M fun x => sameBit (i x) (j x) := PTS.cond' p q q.not'

theorem pts_incoming (b : PTS M B) (s : PTS M S) (f : PTS M V) (g : PTS M W)
    (i : PTS M u) (j : PTS M v) (k : PTS M w) :
    PTS M fun q => incoming (B q) (S q) (V q) (W q) (u q) (v q) (w q) :=
  (pts_sameBit (pts_live j) (pts_isActive b s f)).and'
    ((pts_sameBit (pts_live k) (pts_isActive b s g)).and'
      (((pts_live i).not'.or' (pts_agree i.fst'.snd'.snd' (pts_both b s))).and'
        (pts_next i j k)))

end HasseJump.Frontier.Detour.Leaf.Port.Discovery.Numbered.Program.Local
