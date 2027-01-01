import MathProofs.HasseJump.BagLeafReadStep

/-! # First derivations for the directional scan

A first arrival charges each additional retained fork to an iteration.
The budget applies separately at every original nonterminal. All the
messages keep their original keys throughout this construction.
-/

namespace HasseJump.Frontier.Detour.Leaf.Direction
open Finset Guide

variable {n k i d : ℕ} {G : Fin n → Fin n → Bool} {U A C : Area n}
  {s t : Target n} {H : Reader n} {T : Book n (Receipt n)} {L : Rows n}

def readTips (G : Fin n → Fin n → Bool) (U A : Area n) (k : ℕ) (C : Area n) (i : ℕ) :
    Book n (Receipt n) :=
  ⟨tips G U A k C i,fun v => ⟨.tip C i,.tip v.1,.tip v.1⟩⟩

theorem readTips_spec :
    (readTips G U A k C i).Records (tips G U A k C i) (Stored G U A k (.tip C i) 0) := by
  refine ⟨rfl,?_⟩
  intro v hit
  obtain ⟨B,m,rfl⟩ := mem_image.mp hit
  rw [offers_eq] at m
  have sub : C ⊆ B := (mem_filter.mp m).2.1.symm.le.trans inter_subset_left
  have eq : forced G U B C = B := by
    simp [forced,spread,sdiff_eq_empty_iff_subset.mpr sub]
  refine ⟨rfl,⟨.tip _ _,.tip m,.tip _,Valid.tip (mem_powerset.mp (mem_filter.mp m).1),
    Prod.ext rfl eq⟩,le_rfl,by simp [readTips,forks]⟩

def nextCopy (G : Fin n → Fin n → Bool) (U A : Area n) (k : ℕ) (H : Reader n)
    (C : Area n) (i : ℕ) (s t : Target n) (T : Book n (Receipt n)) :=
  readStep G U A k H C i (.fork C i s t) (.tip ∅ 0) (.fork C i s t)
    T (readTips G U A k ∅ 0)

theorem readRounds_spec (sym : ∀ x y, G x y = G y x) (ok : Reader.Sound G U k H)
    (base : T.Records L (Stored G U A k (.fork C i s t) d)) (j : ℕ) :
    (Book.run (nextCopy G U A k H C i s t) T j).Records
      (rounds (repeatStep G U A k H.test C i s t) L j)
      (Stored G U A k (.fork C i s t) (d+j)) := by
  induction j with
  | zero => exact base
  | succ j ih =>
    have old : (Book.run (nextCopy G U A k H C i s t) T j).Records
        (rounds (repeatStep G U A k H.test C i s t) L j)
        (Stored G U A k (.fork C i s t) (d+j+1)) :=
      ⟨ih.1,fun v m => (ih.2 v m).weaken (Nat.le_succ _)⟩
    refine old.keep (readStep_spec (d := d+j) (e := 0) sym ok ih readTips_spec ?_)
    intro p q a b
    cases b
    exact .more a

def readScan (G : Fin n → Fin n → Bool) (U A : Area n) (k : ℕ) (H : Reader n) :
    Target n → Book n (Receipt n)
  | .tip C i => readTips G U A k C i
  | .fork C i s t =>
    let base := readStep G U A k H C i s t (.fork C i s t)
      (readScan G U A k H s) (readScan G U A k H t)
    Book.run (nextCopy G U A k H C i s t) base (budget U A k)

def positions : Target n → ℕ
  | .tip _ _ => 0
  | .fork _ _ s t => positions s + positions t + 1

def allowance (U A : Area n) (k : ℕ) (s : Target n) :=
  positions s * (budget U A k + 1)

theorem readScan_spec (sym : ∀ x y, G x y = G y x) (ok : Reader.Sound G U k H) (s : Target n) :
    (readScan G U A k H s).Records (scan G U A k H.test s)
      (Stored G U A k s (allowance U A k s)) := by
  induction s with
  | tip C i =>
    rw [readScan,scan,allowance,positions,zero_mul]
    exact readTips_spec
  | fork C i s t il ir =>
    have cost : allowance U A k (.fork C i s t) =
        allowance U A k s + allowance U A k t + 1 + budget U A k := by
      simp only [allowance,positions,Nat.add_mul,one_mul]
      omega
    rw [readScan,scan,cost]
    exact readRounds_spec sym ok (readStep_spec sym ok il ir (fun a b => .fork a b)) _

end HasseJump.Frontier.Detour.Leaf.Direction
