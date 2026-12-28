import MathProofs.HasseJump.AnnotationSparseCuts

/-! # Boolean tests for the third point, pairs and root acceptance -/

namespace HasseJump.Clique.Verifier.Sparse

variable {K I : Type} {e : K → I} {p q : K → Bool} {P Q : I → Prop}

private theorem arrow {a b c d : Prop} (h : a ↔ b) (k : c ↔ d) :
    (a → c) ↔ (b → d) :=
  ⟨fun f x => k.mp (f (h.mpr x)),fun f x => k.mpr (f (h.mp x))⟩

def degreeBit (s : Next (Next Raw) K) (p q : K → Bool) : Bool :=
  points s fun t =>
    let edge := incident t.1.chosen
    let x := fun i : K × Bool => p i.1
    let y := fun i : K × Bool => q i.1
    let samePoint := overlap t.1 y Prod.snd
    decide ((edge x y = true → edge x Prod.snd = true → samePoint = true) ∧
      (edge y x = true → edge Prod.snd x = true → samePoint = true))

theorem degreeBit_iff (s : Next (Next Raw) K) (h : Reads e p P) (k : Reads e q Q) :
    degreeBit s p q = true ↔ degrees (extend (extend Raw.read) e s) P Q := by
  unfold degreeBit degrees
  apply points_iff Raw.read e s
  intro t
  have z := lastBit e
  have a := incident_iff t.1.chosen h.keep k.keep
  have b := incident_iff t.1.chosen h.keep z
  have c := incident_iff t.1.chosen k.keep h.keep
  have d := incident_iff t.1.chosen z h.keep
  have eq := overlap_iff t.1 k.keep z
  simp only [decide_eq_true_eq]
  exact and_congr (arrow a (arrow b eq)) (arrow c (arrow d eq))

variable [DecidableEq K]

def coverBit (s : Next (Next Raw) K) (p q : K → Bool) : Bool :=
  beforeBit (cut s) p q && points s fun t =>
    decide (beforeBit t (p ∘ Prod.fst) Prod.snd = true →
      ¬ beforeBit t Prod.snd (q ∘ Prod.fst) = true)

theorem coverBit_iff (s : Next (Next Raw) K) (h : Reads e p P) (k : Reads e q Q) :
    coverBit s p q = true ↔ coverAt (extend (extend Raw.read) e s) P Q := by
  rw [coverBit,Bool.and_eq_true,beforeBit_iff _ h k,read_cut,coverAt]
  apply and_congr Iff.rfl
  apply points_iff Raw.read e s
  intro t
  rw [decide_eq_true_eq,beforeBit_iff _ h.keep (lastBit e),beforeBit_iff _ (lastBit e) k.keep]

def pairBit (s : Next (Next Raw) K) (p q : K → Bool) : Bool :=
  let arc := incident (s.1.edges false) p q
  let sel := incident (s.1.edges true) p q
  let cov := coverBit s p q
  let u := cut s
  decide ((arc = true → ¬ path u false q p = true) ∧
    (sel = true → cov = true) ∧ degreeBit s p q = true ∧
    (cov = true → ¬ sel = true → ¬ path u true q p = true))

theorem pairBit_iff (s : Next (Next Raw) K) (h : Reads e p P) (k : Reads e q Q) :
    pairBit s p q = true ↔ checkPair (extend (extend Raw.read) e s) P Q := by
  have back (b : Bool) := path_iff (cut s) b k h
  simp only [read_cut] at back
  have sel := edge_read s.1 true h k
  have cov := coverBit_iff s h k
  simp only [pairBit,decide_eq_true_eq]
  exact and_congr (arrow (edge_read s.1 false h k) (not_congr (back false)))
    (and_congr (arrow sel cov) (and_congr (degreeBit_iff s h k)
      (arrow cov (arrow (not_congr sel) (not_congr (back true))))))

def acceptBit (s : Store K) : Bool :=
  points s fun t => points t fun u => pairBit u (fun i => i.1.2) Prod.snd

theorem acceptBit_iff (e : K → I) (s : Store K) :
    acceptBit s = true ↔ Accept (decode e s) := by
  unfold acceptBit Accept
  apply points_iff (extend (extend Raw.read)) e s
  intro t
  apply points_iff (extend Raw.read) (markKey e) t
  intro u
  exact pairBit_iff u (lastBit e).keep (lastBit (markKey e))

end HasseJump.Clique.Verifier.Sparse
