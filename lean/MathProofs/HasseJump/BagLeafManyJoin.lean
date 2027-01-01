import MathProofs.HasseJump.BagLeafManyPacking
import MathProofs.HasseJump.BagLeafManyAlignment

/-! # The rounded test and the outgoing comparison in one step -/

namespace HasseJump.Frontier.Detour.Leaf.Port.Many.Converse
open Finset Guide Interior Interior.Weave Slack Discovery

variable {m n : ℕ} {c : Scan m n} {B F : Area n} {x y : Entry m n}
  {p : Fin m → Slot n} {t : Target n} {a b : Slot n}

def FitsAt (c : Scan m n) (B F : Area n) (p : Fin m → Slot n) (j : ℕ) :=
  (∀ i, (body (p i)).mask ⊆ B ∧ (body (p i)).boundary ⊆ F) ∧
    B.card + ∑ i, load (p i) ≤ c.k+1 ∧
    roundUp (c.price (B ∩ c.site.out)) (c.k+1 - (B ∩ c.site.out).card)
      ((B \ c.site.out).card + ∑ i, load (p i)) ≤ j

def Result (c : Scan m n) (B F : Area n) (p : Fin m → Slot n) (t : Target n) :=
  ∃ v : Entry m n, Proved c v ∧ v.bag = B ∧ v.seen = F ∧ v.slots = p ∧ Raises v.head.target t

def Sends (c : Scan m n) (B : Area n) (x : Entry m n) (a : Slot n) :=
  BelowSlot ((keep B c.site.out (cell x)).map Head.target) a

theorem sent_zero (c : Scan m n) (B : Area n) : Sends c B zero none := by
  simp [Sends,keep,active,cell,zero]
  exact .off

theorem sends {s : Target n} (c : Scan m n) (B : Area n) (h : Raises x.head.target s) :
    Sends c B x (pruneAt c.site.out B x.seen s) := by
  by_cases e : x.seen ∩ c.site.out ⊆ B
  · simp [Sends,pruneAt,keep,active,cell,e]; exact .off
  simp [Sends,pruneAt,keep,active,cell,e]; exact .on h

theorem joint_step (ok : Weave.Padded t) (mask : t.mask = B ∩ c.site.out)
    (fit : FitsAt c B F p (load (some t))) (area : B ⊆ c.site.area)
    (seen : F ⊆ c.site.area) (names : F = B ∪ (x.seen ∪ y.seen))
    (al : allows c.graph c.site.area B (x.bag,x.seen) = true)
    (ar : allows c.graph c.site.area B (y.bag,y.seen) = true)
    (apart : x.seen ∩ y.seen ⊆ B)
    (flow : ∀ i, follows (p i) (x.slots i) (y.slots i) = true)
    (l : PackedAt c x) (r : PackedAt c y)
    (run : Enables c (alphabet (config c)) (rowOf x) (rowOf y))
    (sa : Sends c B x a) (sb : Sends c B y b)
    (up : Raises (expandAt t.mask (load (some t)) a b) t) : Result c B F p t := by
  let seed : Entry m n := ⟨B,F,p,.tip ∅ 0⟩
  let v := {seed with head := output (config c) (cell seed) (cell x) (cell y)}
  have g : graphOK (config c) (cell v) (cell x) (cell y) := ⟨area,names,al,ar,apart⟩
  obtain ⟨pack,forward,back⟩ := packed_step (c := c) (v := v) (x := x) (y := y)
    g fit.2.1 rfl l r
  rw [output_eq] at forward
  have test : Many.test c (rowOf v) (rowOf x) (rowOf y) = true := by
    exact decide_eq_true ⟨pack.1.sub,seen,fun i => ⟨(fit.1 i).1,(fit.1 i).2,flow i⟩,
      fit.2.1,names,al,ar,apart,compareOut_iff.mpr forward⟩
  refine ⟨v,⟨pack,run _ (listed pack) test⟩,rfl,rfl,rfl,compare_into back ?_ ok⟩
  rw [mask] at up
  apply compare_into _ up ok
  have h := expand_mono (B ∩ c.site.out) fit.2.2 sa sb
  simpa only [rawTarget,amountOut,rounded,Interior.raw,config,v,seed,cell,load,Nat.add_zero] using h

end HasseJump.Frontier.Detour.Leaf.Port.Many.Converse
