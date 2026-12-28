import MathProofs.HasseJump.AnnotationSparseGuards

/-! # Pair slots in the old palette, then remove the tags and spent slots -/

namespace HasseJump.Clique.Verifier.Sparse

variable {K : Type} (p q : Panel K)

def crossBit (b : Bool) (x y : Bool × Ports K) : Bool :=
  b && x.2.2.2 && y.2.2.1 &&
    match x.1, y.1 with
    | false, true => p x.2.1 y.2.1
    | true, false => q x.2.1 y.2.1
    | _, _ => false

theorem crossBit_iff (b : Bool) (x y : Bool × Ports K) :
    crossBit p q b x y = true ↔ pairing (request p) (request q) b x y := by
  rcases x with ⟨u,x⟩
  rcases y with ⟨v,y⟩
  cases u <;> cases v <;> simp [crossBit,pairing,request,and_assoc]

def remaining (s : Raw (Bool × Ports K)) (i : Bool × Ports K) : Ports K :=
  (i.2.1,
    i.2.2.1 && decide (¬ occupied s (fun j => crossBit p q true j i) = true),
    i.2.2.2 && decide (¬ occupied s (fun j => crossBit p q true i j) = true))

theorem remaining_eq (s : Raw (Bool × Ports K)) (i : Bool × Ports K) :
    remaining p q s i = consume (request p) (request q) (Raw.read id s).1 i := by
  have inEq := occupied_iff s (show Reads id (fun j => crossBit p q true j i)
    (fun j => pairing (request p) (request q) true j i) from fun j => crossBit_iff p q true j i)
  have outEq := occupied_iff s (show Reads id (fun j => crossBit p q true i j)
    (fun j => pairing (request p) (request q) true i j) from fun j => crossBit_iff p q true i j)
  refine Prod.ext rfl (Prod.ext (Bool.eq_iff_iff.mpr ?_) (Bool.eq_iff_iff.mpr ?_))
  · simp only [remaining,consume,Bool.and_eq_true,decide_eq_true_eq,inEq]
  · simp only [remaining,consume,Bool.and_eq_true,decide_eq_true_eq,outEq]

variable [DecidableEq K]

def tag (b : Bool) (s : Store (Ports K)) : Store (Bool × Ports K) :=
  engine.change (fun i => (b,i)) (fun _ _ _ => false) s

theorem read_tag (b : Bool) (s : Store (Ports K)) :
    decode id (tag b s) = machine.update (fun i => (b,i)) (fun _ _ _ => False) (decode id s) :=
  engine_correct.change id id (fun i => (b,i)) (fun _ _ _ => false)
    (fun i => (b,i)) (fun _ _ _ => False) (fun _ => rfl) (by simp) s

def connect (s t : Store (Ports K)) : Store (Ports K) :=
  let u := engine.mix (tag false s) (tag true t)
  engine.change (remaining p q u.1) (crossBit p q) u

theorem read_connect (s t : Store (Ports K)) :
    decode id (connect p q s t) = splice (request p) (request q) (decode id s) (decode id t) := by
  let u := engine.mix (tag false s) (tag true t)
  have step := engine_correct.change id id (remaining p q u.1) (crossBit p q)
    (consume (request p) (request q) (decode id u).1.1) (pairing (request p) (request q))
    (remaining_eq p q u.1) (crossBit_iff p q) u
  change decode id (engine.change (remaining p q u.1) (crossBit p q) u) = _
  rw [step]
  simp only [u,engine_correct.mix,read_tag,splice]

end HasseJump.Clique.Verifier.Sparse
