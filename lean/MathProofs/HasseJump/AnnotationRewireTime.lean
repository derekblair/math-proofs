import MathProofs.HasseJump.AnnotationRewire

/-! # Cost of a relabelling rule with a shared environment
-/

namespace HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire
open HasseTreedepth Param

variable {X K L A B : Type} [Code X] [Code K] [Code L] [Code A] [Code B]
  {M : CostModel} {r : X → Rule K L}

structure RuleTime (M : CostModel) (r : X → Rule K L) : Prop where
  send : PTS M fun z : X × K => (r z.1).send z.2
  add : ∀ b, PTS M fun z : X × K × K => (r z.1).add b z.2.1 z.2.2

namespace RuleTime

theorem up (h : RuleTime M r) : RuleTime M fun x => (r x).up :=
  ⟨((PTS.fst.pair PTS.snd.fst').comp h.send).pair PTS.snd.snd',
    fun b => (PTS.fst.pair (PTS.snd.fst'.fst'.pair PTS.snd.snd'.fst')).comp (h.add b)⟩

theorem pairMap (h : RuleTime M r) :
    PTS M fun z : X × K × K => Raw.relabel (r z.1).send z.2 :=
  ((PTS.fst.pair PTS.snd.fst').comp h.send).pair ((PTS.fst.pair PTS.snd.snd').comp h.send)

theorem rows (h : RuleTime M r) {xs : X × BaseData K → List (K × K)} (u : PTS M xs) :
    PTS M fun z => (xs z).map (Raw.relabel (r z.1).send) :=
  PTS.map₂ (F := fun z : X × BaseData K => Raw.relabel (r z.1).send) u ((PTS.fst.fst'.pair PTS.snd).comp h.pairMap)

theorem extra (h : RuleTime M r) (b : Bool) :
    PTS M fun z : X × BaseData K => (r z.1).extra b z.2.1 :=
  PTS.filter₂ (P := fun (z : X × BaseData K) (ij : K × K) => (r z.1).add b ij.1 ij.2)
    (PTS.product' PTS.snd.fst' PTS.snd.fst') ((PTS.fst.fst'.pair PTS.snd).comp (h.add b))

theorem base (h : RuleTime M r) :
    PTS M fun z : X × BaseData K => (r z.1).base z.2 := by
  have used : PTS M fun z : X × BaseData K => z.2.1.map (r z.1).send :=
    PTS.map₂ (F := fun z : X × BaseData K => (r z.1).send) PTS.snd.fst' ((PTS.fst.fst'.pair PTS.snd).comp h.send)
  exact used.pair ((h.rows PTS.snd.snd'.fst').pair
    ((h.rows (PTS.append' PTS.snd.snd'.snd'.fst' (h.extra false))).pair
      (h.rows (PTS.append' PTS.snd.snd'.snd'.snd' (h.extra true)))))

theorem liftMap (h : RuleTime M r) (f : X → A → B)
    (lower : PTS M fun z : X × A => f z.1 z.2) :
    PTS M fun z : X × BaseData K × List A => (r z.1).liftMap (f z.1) z.2 :=
  ((PTS.fst.pair PTS.snd.fst').comp h.base).pair ((PTS.fst.pair PTS.snd.snd').comp
    (PTS.map (f := fun z : X × A => f z.1 z.2) lower))

set_option synthInstance.maxSize 1024 in
theorem store (h : RuleTime M r) :
    PTS M fun z : X × StoreData K => (r z.1).applyStore z.2 := by
  let a := fun x => (r x).up.up.up.up.base
  let b := fun x => (r x).up.up.up.liftMap (a x)
  let c := fun x => (r x).up.up.liftMap (b x)
  let d := fun x => (r x).up.liftMap (c x)
  exact h.liftMap d (h.up.liftMap c (h.up.up.liftMap b
    (h.up.up.up.liftMap a h.up.up.up.up.base)))

end RuleTime

end HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire
