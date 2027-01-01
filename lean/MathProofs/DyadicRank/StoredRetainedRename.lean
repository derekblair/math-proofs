import MathProofs.DyadicRank.StoredRetainedJet

/-! Translate destructive register assignments into fresh six-word
records. Both operands are read from the old version table. Every
literal reserves its own four-word header too. -/
noncomputable section
namespace DyadicRank.StoredRetained.Lower
open StoredBit.Stream StoredLift
variable {I : Type} {m q : ℕ}

structure State (q : ℕ) where
  tab : Array ℕ
  body : Code (ZMod q)
  next : ℕ
  accesses : ℕ

def State.addr (s : State q) (e : I ≃ Fin m) (j : I) :=
  s.tab[(e j).val]?.getD 0

def startFile (q r : ℕ) (e : I ≃ Fin m) (addr : I → ℕ) : State q :=
  ⟨Array.ofFn fun i => addr (e.symm i),[.leaf 4 0],address r+6,m⟩

theorem start_addr (q r : ℕ) (e : I ≃ Fin m) (addr : I → ℕ) (j : I) :
    (startFile q r e addr).addr e j = addr j := by
  simp [State.addr,startFile]

def inputs : Tape.Gate I → ℕ
  | .const _ => 0
  | .add _ _ | .mul _ _ => 2

def command (f : I → ℕ) : Tape.Gate I → Cmd (ZMod q)
  | .const z => .leaf 4 (z : ZMod q)
  | .add x y => .gate ⟨0,f x,f y,some 1⟩
  | .mul x y => .gate ⟨0,f x,f y,none⟩

def step (e : I ≃ Fin m) (s : State q) (j : I) (g : Tape.Gate I) : State q :=
  let u := command (q := q) (s.addr e) g
  ⟨s.tab.setIfInBounds (e j).val (s.next+4),u :: s.body,s.next+6,s.accesses+(inputs g+1)⟩

def translate (e : I ≃ Fin m) : Tape.Code I → State q → State q
  | [], s => s
  | (j,g)::cs, s => translate e cs (step e s j g)

theorem step_here (e : I ≃ Fin m) (s : State q) (j : I) (g : Tape.Gate I)
    (hs : s.tab.size = m) : (step e s j g).addr e j = s.next+4 := by
  have hi := (e j).isLt.trans_eq hs.symm
  simp [State.addr,step,Array.getElem?_setIfInBounds_self_of_lt hi]

theorem step_other (e : I ≃ Fin m) (s : State q) (j : I) (g : Tape.Gate I)
    {i : I} (hi : i ≠ j) : (step e s j g).addr e i = s.addr e i := by
  have hn : (e j).val ≠ (e i).val := fun h => hi (e.injective (Fin.ext h.symm))
  simp only [State.addr,step,Array.getElem?_setIfInBounds_ne hn]

theorem size_spec (e : I ≃ Fin m) (cs : Tape.Code I) (s : State q) :
    let t := translate e cs s
    t.next = s.next+6*cs.length ∧ t.body.length = s.body.length+cs.length ∧
      t.accesses ≤ s.accesses+3*cs.length ∧ t.tab.size = s.tab.size := by
  induction cs generalizing s with
  | nil => simp [translate]
  | cons a cs ih =>
    obtain ⟨j,g⟩ := a
    have h : inputs g ≤ 2 := by cases g <;> simp [inputs]
    obtain ⟨hn,hl,ha,ht⟩ := ih (step e s j g)
    simp only [translate,step,List.length_cons,Array.size_setIfInBounds] at *
    exact ⟨by omega,by omega,by omega,ht⟩

end DyadicRank.StoredRetained.Lower
