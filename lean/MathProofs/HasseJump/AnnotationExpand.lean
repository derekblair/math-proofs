import MathProofs.HasseJump.AnnotationData

/-! # Paying for repeated subset formation

The fold doubles its accumulator. We need termination in the model,
without a polynomial bound on the size of this intermediate result.
-/

namespace HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire
open HasseTreedepth Param

variable {A B X : Type}

def extendLists (ys : List (List A)) (x : A) :=
  ys ++ ys.map (fun y => x :: y)

def choicesOf (xs : List A) := xs.reverse.foldl extendLists [[]]

def rawLists (xs : List A) : List (BaseData A) :=
  let p := choicesOf (xs ×ˢ xs)
  choicesOf xs ×ˢ (p ×ˢ (p ×ˢ p))

def entries (k : ℕ) : List (Entry ℕ) :=
  let bits := [false,true]
  let u := List.range k ×ˢ (bits ×ˢ bits)
  let v := u ×ˢ bits
  let w := v ×ˢ bits
  let x := w ×ˢ bits
  let y := x ×ˢ bits
  let d := rawLists x ×ˢ choicesOf (rawLists y)
  let c := rawLists w ×ˢ choicesOf d
  let a := rawLists v ×ˢ choicesOf c
  (rawLists u ×ˢ choicesOf a) ×ˢ bits

abbrev Mask := List (ℕ × ℕ)

def masks (k : ℕ) : List Mask := choicesOf (List.range k ×ˢ List.range k)

def Can (M : CostModel) [Code A] [Code B] (f : A → B) : Prop :=
  ∃ t, M.Runs f t

variable {M : CostModel} [Code A] [Code B] [Code X]

theorem can_pts {f : A → B} (h : PTS M f) : Can M f := by
  obtain ⟨t,r,_⟩ := h.1
  exact ⟨t,r⟩

theorem Can.comp {f : X → A} {g : A → B} (p : Can M f) (q : Can M g) :
    Can M fun x => g (f x) := by
  obtain ⟨_,a⟩ := p
  obtain ⟨_,b⟩ := q
  exact ⟨_,M.comp a b⟩

theorem Can.pair {f : X → A} {g : X → B} (p : Can M f) (q : Can M g) :
    Can M fun x => (f x,g x) := by
  obtain ⟨_,a⟩ := p
  obtain ⟨_,b⟩ := q
  exact ⟨_,M.pair a b⟩

theorem Can.cross {f : X → List A} {g : X → List B} (p : Can M f) (q : Can M g) :
    Can M fun x => f x ×ˢ g x :=
  (p.pair q).comp (can_pts (PTS.product' PTS.fst PTS.snd))

theorem Can.expand {f : X → List A} (p : Can M f) :
    Can M fun x => choicesOf (f x) := by
  have step : PTS M fun q : Unit × List (List A) × A => extendLists q.2.1 q.2.2 :=
    PTS.append' PTS.snd.fst'
      (PTS.map₂ (F := fun (q : Unit × List (List A) × A) y => q.2.2 :: y) PTS.snd.fst'
        (PTS.cons' PTS.fst.snd'.snd' PTS.snd))
  obtain ⟨_,r⟩ := can_pts step
  have rev : PTS M fun xs : List A => xs.reverse := Frontier.pts_reverse PTS.ident
  have prep : Can M fun x => ((),([[]] : List (List A)),(f x).reverse) :=
    (can_pts (PTS.const ())).pair ((can_pts (PTS.const [[]])).pair (p.comp (can_pts rev)))
  obtain ⟨_,a⟩ := prep
  have build := M.comp a (M.foldl r)
  exact ⟨_,build⟩

theorem Can.raw {f : X → List A} (p : Can M f) :
    Can M fun x => rawLists (f x) := by
  have r := (p.cross p).expand
  exact p.expand.cross (r.cross (r.cross r))

set_option synthInstance.maxSize 1024 in
theorem can_entries (M : CostModel) : Can M entries := by
  have bits : Can M fun _ : ℕ => [false,true] := can_pts (PTS.const _)
  have u := (can_pts (M := M) PTS.range).cross (bits.cross bits)
  have v := u.cross bits
  have w := v.cross bits
  have x := w.cross bits
  have d := x.raw.cross (x.cross bits).raw.expand
  have c := w.raw.cross d.expand
  have a := v.raw.cross c.expand
  exact (u.raw.cross a.expand).cross bits

theorem can_masks (M : CostModel) : Can M masks :=
  ((can_pts PTS.range).cross (can_pts PTS.range)).expand

end HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire
