import MathProofs.HasseJump.CountSeed

/-! # Visiting named binary rows in a fork

A partial product carries a binary score and the exponent of its sign.
The first rejection skips a whole inner scan. No integer coefficient
of a child is examined.
-/

namespace HasseJump.CountProgram.Targets
open Sheets Builder SignedBags Frontier
open Binary (Word value)

abbrev Named := Key × Names
abbrev Packet := Key × ℕ
abbrev Next := Names → Packet → Line

def blank (b g : List ℕ) : Packet :=
  let bits := b.map fun _ => false
  ((⟨g,bits,bits⟩,[]),classCount g)

def advance (b c : List ℕ) (s : Packet) (t : Key) : Bool × Packet :=
  let i := overlap b c
  let g := (project b i s.1.1).g
  let p := project c i t.1
  let u := expand i b p s.1.1.g
  (eqN g p.g && compat s.1.1 u,
    (merge s.1.1 u,Binary.add s.1.2 t.2),s.2 + classCount g)

def consume (b c : List ℕ) (xs : List Named) (s : Packet) (k : Next) : Line :=
  xs.flatMap fun t =>
    let q := advance b c s t.1
    bif q.1 then k t.2 q.2 else []

def finishPair (r : Key) (i j : Names) (s : Packet) : Line :=
  bif stateEq s.1.1 r.1 && numericEq s.1.2 r.2 then productTerm i j s.2 else []

def joinLine (b c e : List ℕ) (xs ys : List Named) (r : Key) : Guarded.RowLine :=
  Guarded.mark [] (consume b c xs (blank b r.1.g) fun i s =>
    consume b e ys s (finishPair r i))

def decodeNamed (t : Named) : Row × Names := (decodeKey t.1,t.2)

def Aligned (xs : List Named) (rs : List Row) (i : Row → Names) : Prop :=
  xs.map decodeNamed = rs.map fun r => (r,i r)

section
open scoped Classical
variable {V : Type} [DecidableEq V] (f : V ↪ ℕ) (b c : List V)

private theorem step_eq (s : Packet) (t : Named) (k : Next) (v : Names → Sink)
    (h : ∀ a u, k a u = v a (decodeKey u.1) (polarity u.2)) :
    (let q := advance (b.map f) (c.map f) s t.1
     bif q.1 then k t.2 q.2 else []) =
      via b c (decodeKey s.1) (decodeKey t.1) (polarity s.2) (v t.2) := by
  have ov : overlap (b.map f) (c.map f) = (overlap b c).map f := by
    simp [overlap,List.filter_map,Function.comp_def]
  unfold decodeKey
  simp only [advance,ov,Transport.project_map,Transport.expand_map,Bool.cond_eq_ite,
    Bool.and_eq_true,eqN_iff,h,decodeKey,Binary.value_add,Nat.cast_add,polarity_add,
    classCount_eq,via]
  split
  · next a => rw [ite_eq_left a.1,ite_eq_left a.2]
  · next a =>
    split
    · next g => rw [ite_eq_right (fun u => a ⟨g,u⟩)]
    · rfl

private theorem consume_eq (xs : List Named) (rs : List Row) (i : Row → Names)
    (ok : Aligned xs rs i) (s : Packet) (k : Next) (v : Names → Sink)
    (h : ∀ a u, k a u = v a (decodeKey u.1) (polarity u.2)) :
    consume (b.map f) (c.map f) xs s k =
      visit b c rs (fun r => v (i r)) (decodeKey s.1) (polarity s.2) := by
  let g := fun t : Row × Names => via b c (decodeKey s.1) t.1 (polarity s.2) (v t.2)
  calc
    _ = (xs.map decodeNamed).flatMap g := by
      rw [List.flatMap_map]
      exact congrArg (fun u : Named → Line => xs.flatMap u)
        (funext fun t => step_eq f b c s t k v h)
    _ = _ := by
      unfold Aligned at ok
      simp only [ok,List.flatMap_map,g,visit,Function.comp_def]

private theorem finishPair_eq (r : Key) (i j : Names) (s : Packet) :
    finishPair r i j s = selectTerm i j (decodeKey r) (decodeKey s.1) (polarity s.2) := by
  have eq : (stateEq s.1.1 r.1 && numericEq s.1.2 r.2) = true ↔
      decodeKey s.1 = decodeKey r := by
    simp [stateEq_iff,numericEq_iff,decodeKey]
  rw [finishPair,Bool.cond_eq_ite,selectTerm]
  exact if_congr eq (productTerm_eq _ _ _) rfl

variable [Fintype V] (w : Weight V)

omit [DecidableEq V] in
private theorem initial (r : Key) {g : V → ℕ} (code : codeL b g = r.1.g) :
    decodeKey (blank (b.map f) r.1.g).1 =
      (stateOf (tied noArcs g) b g,SignedDecisions.score w (tied noArcs g)) := by
  simp [blank,decodeKey,Binary.value,tied,noArcs,SignedDecisions.score,arcsOf,
    stateOf,code,inBits,outBits]

theorem joinLine_eq (e : List V) (xs ys : List Named) (rs ts : List Row)
    (i j : Row → Names) (left : Aligned xs rs i) (right : Aligned ys ts j)
    (nd : b.Nodup) (r : Key) {g : V → ℕ} (code : r.1.g = codeL b g) :
    joinLine (b.map f) (c.map f) (e.map f) xs ys r =
      Guarded.mark [] (forkLine (fun _ _ => True) w b c e rs ts i j (decodeKey r)) := by
  let a := Guarded.readOrder b (decodeKey r)
  have ce : (decodeKey r).1.g = codeL b g := code
  obtain ⟨ca,sg⟩ := seed_code nd ce
  have legal : Legal (fun _ _ => True) noArcs (rank a) := by
    apply (legal_iff _).mpr
    rw [tied_eq (real_noArcs (rank a))]
    exact ⟨real_noArcs _,fun _ _ _ => trivial⟩
  have empty : cardRel (tied noArcs (rank a)) = 0 := by simp [cardRel,arcsOf,tied,noArcs]
  let k : Next := fun m s => consume (b.map f) (e.map f) ys s (finishPair r m)
  let v : Names → Sink := fun m => visit b e ts fun y => selectTerm m (j y) (decodeKey r)
  have cont (m : Names) (s : Packet) : k m s = v m (decodeKey s.1) (polarity s.2) :=
    consume_eq f b e ys ts j right s (finishPair r m)
      (fun z => selectTerm m z (decodeKey r)) (finishPair_eq r m)
  rw [Guarded.fork_single b (decodeKey r) w nd]
  apply congrArg (Guarded.mark [])
  refine (consume_eq f b c xs rs i left (blank (b.map f) r.1.g) k v cont).trans ?_
  have st := initial f b w r (g := rank a) ca
  have sign : charge a * polarity (cardRel (tied noArcs (rank a))) =
      polarity (blank (b.map f) r.1.g).2 := by
    rw [empty,show polarity 0 = 1 by rfl,mul_one]
    exact sg
  change _ = Guarded.forkAt b (decodeKey r) w (fun _ _ => True) c e rs ts i j a
  simp only [Guarded.forkAt,if_pos legal,st,sign,v]

end
end HasseJump.CountProgram.Targets
