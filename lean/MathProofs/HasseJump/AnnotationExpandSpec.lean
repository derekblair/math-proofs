import MathProofs.HasseJump.AnnotationExpand

/-! # The generated lists decode in the order of the finite domains
-/

namespace HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire
open HasseTreedepth Param

variable {A B I J : Type}

def Writes (xs : List A) (e : A → I) (d : Domain I) : Prop :=
  xs.map e = d.xs

def setRead [DecidableEq I] (e : A → I) (xs : List A) := (xs.map e).toFinset

namespace Writes
variable {xs : List A} {ys : List B} {e : A → I} {f : B → J}
  {d : Domain I} {u : Domain J}

theorem pair (p : Writes xs e d) (q : Writes ys f u) :
    Writes (xs ×ˢ ys) (Prod.map e f) (d.pair u) := by
  change (xs ×ˢ ys).map (Prod.map e f) = d.xs ×ˢ u.xs
  unfold Writes at p q
  rw [← HasseTreedepth.List.map_product,p,q]

theorem bits : Writes [false,true] id Domain.bools := rfl

theorem mark (p : Writes xs e d) :
    Writes (xs ×ˢ [false,true]) (marked e) (d.pair Domain.bools) := p.pair bits

variable [DecidableEq I]

private theorem subs (l : List A) :
    (choicesOf l).map (setRead e) = Domain.subsets (l.map e) := by
  induction l with
  | nil => simp [choicesOf,setRead,Domain.subsets]
  | cons a l ih =>
    have eq : choicesOf (a :: l) = extendLists (choicesOf l) a := by
      simp only [choicesOf,List.reverse_cons,List.foldl_append,List.foldl_cons,List.foldl_nil]
    rw [eq,extendLists,List.map_append,List.map_cons,Domain.subsets,← ih]
    simp only [List.map_map,Function.comp_def,setRead,List.map_cons,List.toFinset_cons]

theorem sets (p : Writes xs e d) :
    Writes (choicesOf xs) (setRead e) d.sets := by
  change (choicesOf xs).map (setRead e) = Domain.subsets d.xs
  unfold Writes at p
  rw [subs,p]

theorem raw (p : Writes xs e d) : Writes (rawLists xs) (baseRead e) d.raws := by
  have r := (p.pair p).sets
  have h := p.sets.pair (r.pair (r.pair r))
  let make := fun z : Finset I × Finset (I × I) × Finset (I × I) × Finset (I × I) =>
    Raw.mk z.1 z.2.1 z.2.2.1 z.2.2.2
  unfold Writes at h
  have m := congrArg (List.map make) h
  rw [List.map_map] at m
  exact m

theorem layer [DecidableEq J] (p : Writes xs e d) (q : Writes ys f u) :
    Writes (rawLists xs ×ˢ choicesOf ys)
      (fun z => (baseRead e z.1,setRead f z.2)) (d.raws.pair u.sets) :=
  p.raw.pair q.sets

end Writes

variable {k : ℕ} [NeZero k]

def colour (k : ℕ) [NeZero k] (i : ℕ) : Fin k :=
  ⟨i % k,Nat.mod_lt _ (NeZero.pos k)⟩

theorem colour_val (i : Fin k) : colour k i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)

theorem writes_colours (k : ℕ) [NeZero k] :
    Writes (List.range k) (colour k) (Domain.colours k) := by
  change (List.range k).map (colour k) = List.finRange k
  rw [← List.map_coe_finRange_eq_range,List.map_map,
    show colour k ∘ Fin.val = id from funext colour_val,List.map_id]

theorem entries_eq (k : ℕ) [NeZero k] :
    (entries k).map (entryRead (colour k)) = (reports k).xs := by
  letI := ground.lift.eq (((Ports (Fin k) × Bool) × Bool) × Bool)
  letI := ground.lift.lift.eq ((Ports (Fin k) × Bool) × Bool)
  letI := ground.lift.lift.lift.eq (Ports (Fin k) × Bool)
  have u := (writes_colours k).pair (Writes.bits.pair Writes.bits)
  have v := u.mark
  have w := v.mark
  have x := w.mark
  have d := x.layer x.mark.raw
  have c := w.layer d
  have a := v.layer c
  exact (u.layer a).pair Writes.bits

def maskRead (k : ℕ) [NeZero k] (p : Mask) : Panel (Fin k) :=
  fun i j => decide ((i,j) ∈ setRead (Raw.relabel (colour k)) p)

theorem masks_eq (k : ℕ) [NeZero k] :
    (masks k).map (maskRead k) = (matrices k).xs := by
  have h := ((writes_colours k).pair (writes_colours k)).sets
  unfold Writes at h
  have m := congrArg (List.map (fun s : Finset (Fin k × Fin k) =>
    fun i j => decide ((i,j) ∈ s))) h
  rw [List.map_map] at m
  exact m

end HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire
