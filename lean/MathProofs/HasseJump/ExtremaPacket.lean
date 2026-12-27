import MathProofs.HasseJump.ExtremaAssemblySpec
import MathProofs.HasseJump.CountHistogramCost

/-! # A single program and one degree tag per root row

The numeric evaluator never needs an expression, a palette or a weak
order. It forms the bin tests from the tags and shares the entire memory.
-/
namespace HasseJump.Extrema.Program
open Clique CountProgram HasseTreedepth Param Finset
open Binary (Word value)

abbrev Tags := List (ℕ × ℕ)
abbrev Packet := ℕ × Plan × Tags

def flags (xs : Tags) (j : ℕ) : Flags := xs.map fun e => (e.1,decide (e.2 = j))

def bin (q : Packet) (j : ℕ) := finish q.1 q.2.1 (flags q.2.2 j)

def bins (q : Packet) : List Word :=
  Window.outputs q.1 q.2.1 true ((List.range (q.1+1)).map (flags q.2.2))

theorem bins_eq (q : Packet) : bins q = (List.range (q.1+1)).map (bin q) := by
  have pass (f : Flags) : Guarded.screen true f = f := by
    induction f with
    | nil => rfl
    | cons e f ih =>
      rw [Guarded.screen,List.map_cons]
      exact congrArg₂ List.cons (Prod.ext rfl (Bool.and_true e.2)) ih
  simp only [bins,Window.outputs,List.map_map,Function.comp_def]
  apply congrArg (fun g : ℕ → Word => (List.range (q.1+1)).map g)
  funext j
  exact congrArg (finish q.1 q.2.1) (pass (flags q.2.2 j))

theorem bins_shape (q : Packet) :
    (bins q).length = q.1+1 ∧ ∀ w ∈ bins q, w.length = 2*q.1+1 := by
  rw [bins_eq]
  refine ⟨by rw [List.length_map,List.length_range],?_⟩
  intro w hw
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hw
  exact finish_length _ _ _

variable {M : CostModel}

theorem pts_flags : PTS M fun x : Tags × ℕ => flags x.1 x.2 :=
  PTS.map₂ (F := fun (x : Tags × ℕ) (e : ℕ × ℕ) => (e.1,decide (e.2 = x.2)))
    PTS.fst (PTS.snd.fst'.pair (PTS.eq' PTS.snd.snd' PTS.fst.snd'))

theorem pts_bins : PTS M bins := by
  have q : PTS M fun x : Packet => x := PTS.ident
  have js := PTS.range' (q.fst'.add (PTS.const 1))
  have fs : PTS M fun x : Packet => (List.range (x.1+1)).map (flags x.2.2) :=
    PTS.map₂ js (((pts_up q.snd'.snd').pair PTS.snd).comp pts_flags)
  exact (q.fst'.pair (q.snd'.fst'.pair ((PTS.const true).pair fs))).comp Window.pts_outputs

open scoped Classical
noncomputable section
variable {V K : Type} [DecidableEq V] [DecidableEq K] [Fintype V]

def full [Nonempty V] [Nonempty K] (t : Term V K) : Packet :=
  let root := assemble t (fun _ _ => False) false []
  (Fintype.card V,root.1,(layout t false).map fun u => (Builder.addr root.1 (root.2 u).1,u.2))

theorem full_reads [Nonempty V] [Nonempty K] (t : Term V K) (j : ℕ) :
    Reads (full t).2.1 (flags (full t).2.2 j) (table t (fun _ _ => False) false)
      (fun u => if u.2 = j then 1 else 0) := by
  let root := assemble t (fun _ _ => False) false []
  let wire := fun z : Key (Ink K) × ℤ => (Builder.addr root.1 (root.2 z.1).1,decide (z.1.2 = j))
  rw [table_rows,rowsOf]
  refine ⟨wire,?_,?_⟩
  · simp only [flags,full,List.map_map,Function.comp_def,wire,root]
  · intro z hz
    obtain ⟨u,m,rfl⟩ := List.mem_map.mp hz
    have h := (assemble_spec t (fun _ _ => False) false [] (Builder.Keeps.refl [])).2 u m
    exact ⟨h.1.2,by simp [wire]⟩

/-- On the empty carrier the first initial cell supplies the only bin. -/
def prepare (t : Term V K) : Packet :=
  if h : Nonempty V then
    letI : Nonempty V := h
    letI : Nonempty K := ⟨t.color (Classical.choice h)⟩
    full t
  else (0,[],[(0,0)])

theorem prepare_card (t : Term V K) : (prepare t).1 = Fintype.card V := by
  by_cases h : Nonempty V
  · simp only [prepare,dite_eq_left h,full]
  · letI : IsEmpty V := ⟨fun x => h ⟨x⟩⟩
    rw [prepare,dite_eq_right h,Fintype.card_eq_zero]

private theorem empty_bin (j : ℕ) :
    (value (bin (0,[],[(0,0)]) j) : ℤ) = if j = 0 then 1 else 0 := by
  by_cases e : j = 0
  · subst j
    have one : value (finish 0 [] [(0,true)]) = 1 :=
      run_exact (k := 1) (p := []) (out := [(0,0)]) (n := 1) (by decide) (by decide)
    rw [ite_eq_left rfl]
    exact (congrArg (fun n : ℕ => (n : ℤ)) one).trans (by decide)
  · have none : value (finish 0 [] [(0,false)]) = 0 :=
      run_exact (k := 1) (p := []) (out := []) (n := 0) (by decide) (by decide)
    have skip : flags [(0,0)] j = [(0,false)] := by simp [flags,Ne.symm e]
    rw [ite_eq_right e]
    change (value (finish 0 [] (flags [(0,0)] j)) : ℤ) = 0
    rw [skip,none,Nat.cast_zero]

variable {t : Term V K} {E : Sheets.Arcs V}

theorem bin_ranked (pres : t.Presents true (fun x y => E x y = true))
    (d : V → ℕ) (hd : ∀ x y, E x y = true → d x < d y) (j : ℕ) :
    value (bin (prepare t) j) =
      (univ.filter fun S => Feasible E S ∧ cardRel S = j).card := by
  by_cases h : Nonempty V
  · letI : Nonempty V := h
    letI : Nonempty K := ⟨t.color (Classical.choice h)⟩
    rw [prepare,dite_eq_left h]
    exact CountProgram.expression pres d hd j (full_reads t j)
  · have eq := histogram_ranked pres d hd j
    rw [histogram,dite_eq_right h] at eq
    rw [prepare,dite_eq_right h]
    exact_mod_cast (empty_bin j).trans eq

theorem bins_ranked (pres : t.Presents true (fun x y => E x y = true))
    (d : V → ℕ) (hd : ∀ x y, E x y = true → d x < d y) :
    (bins (prepare t)).map value = (List.range (Fintype.card V+1)).map fun j =>
      (univ.filter fun S => Feasible E S ∧ cardRel S = j).card := by
  simp only [bins_eq,prepare_card,List.map_map,Function.comp_def,bin_ranked pres d hd]

theorem bins_covers {lt : V → V → Prop} [DecidableRel lt] [IsStrictOrder V lt]
    (pres : t.Presents true (Covers lt)) :
    (bins (prepare t)).map value = (List.range (Fintype.card V+1)).map fun j =>
      (univ.filter fun S => Feasible (coversB lt) S ∧ cardRel S = j).card := by
  obtain ⟨d,hd⟩ := coversB_labelable (lt := lt)
  exact bins_ranked ⟨pres.1,pres.2.1,fun x y =>
    (pres.2.2 x y).trans (coversB_eq_true lt).symm⟩ d hd

end
end HasseJump.Extrema.Program
