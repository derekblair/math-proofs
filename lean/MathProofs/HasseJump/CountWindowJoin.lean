import MathProofs.HasseJump.CountWindowCatalog
import MathProofs.HasseJump.CountWrites

/-! # Fork instructions for signed score windows

The fork starts with no arcs. Its score is therefore exactly the sum
of the child scores. Check that equality in binary for each pair, then
run the numerical fork on just that pair with all three scores zero.
The existing transfer handles the states, signs and names unchanged.
-/

namespace HasseJump.CountProgram.Window.Catalog
open Sheets Builder SignedBags Frontier

abbrev Named := Postorder.Named Key
abbrev decodeNamed := Postorder.decodeNamed decode
abbrev Aligned := Postorder.Aligned decode

def zeroScore (t : Named) : Targets.Named := ((t.1.1,[]),t.2)

def pairLine (b c e : List ℕ) (r : Key) (x y : Named) : Guarded.RowLine :=
  bif Scores.equal (Scores.plus x.1.2 y.1.2) r.2 then
    Targets.joinLine b c e [zeroScore x] [zeroScore y] (r.1,[])
  else []

def joinLine (b c e : List ℕ) (xs ys : List Named) (r : Key) : Guarded.RowLine :=
  xs.flatMap fun x => ys.flatMap (pairLine b c e r x)

section
open scoped Classical
variable {V : Type} [DecidableEq V] (f : V ↪ ℕ) (b c : List V)

private theorem distribute (s t : Row) (d : ℤ) (ys : List Row) (k : Row → Sink) :
    via b c s t d (fun u p => ys.flatMap fun y => k y u p) =
      ys.flatMap fun y => via b c s t d (k y) := by
  have nil : ([] : Line) = ys.flatMap (fun _ => []) := by
    induction ys with
    | nil => rfl
    | cons _ _ ih => rw [List.flatMap_cons,List.nil_append,← ih]
  by_cases h : (project b (overlap b c) s.1).g = (project c (overlap b c) t.1).g
  · by_cases m : compat s.1 (Frontier.expand (overlap b c) b (project c (overlap b c) t.1) s.1.g) = true
    · simp only [via,if_pos h,if_pos m]
    · simp only [via,if_pos h,if_neg m]
      exact nil
  · simp only [via,if_neg h]
    exact nil

private theorem visit_one (x : Row) (k : Row → Sink) :
    visit b c [x] k = fun s d => via b c s x d (k x) := by
  funext s d
  simp only [visit,List.flatMap_cons,List.flatMap_nil,List.append_nil]

variable [Fintype V] (w : Weight V) (e : List V)

private theorem separate (rs ts : List Row) (i j : Row → Names) (nd : b.Nodup) (r : Row) :
    forkLine (fun _ _ => True) w b c e rs ts i j r =
      rs.flatMap fun x => ts.flatMap fun y =>
        forkLine (fun _ _ => True) w b c e [x] [y] (fun _ => i x) (fun _ => j y) r := by
  have legal : Legal (fun _ _ => True) noArcs (rank (Guarded.readOrder b r)) := by
    apply (legal_iff _).mpr
    rw [tied_eq (real_noArcs (rank (Guarded.readOrder b r)))]
    exact ⟨real_noArcs _,fun _ _ _ => trivial⟩
  simp only [Guarded.fork_single b r w nd,Guarded.forkAt,if_pos legal,visit_one]
  unfold visit
  apply congrArg (fun u : Row → Line => rs.flatMap u)
  funext x
  exact distribute b c _ x _ ts (fun y u p => via b e u y p (selectTerm (i x) (j y) r))

private theorem score_test (nd : b.Nodup) (r : Key) (x y : Named) :
    forkLine (fun _ _ => True) w b c e [decode x.1] [decode y.1]
        (fun _ => x.2) (fun _ => y.2) (decode r) =
      if Scores.decode x.1.2 + Scores.decode y.1.2 = Scores.decode r.2 then
        forkLine (fun _ _ => True) w b c e [(x.1.1,0)] [(y.1.1,0)]
          (fun _ => x.2) (fun _ => y.2) (r.1,0)
      else [] := by
  have order : Guarded.readOrder b (decode r) = Guarded.readOrder b (r.1,0) := rfl
  have zero (g : V → ℕ) : SignedDecisions.score w (tied noArcs g) = 0 := by
    simp [SignedDecisions.score,tied,noArcs,arcsOf]
  rw [Guarded.fork_single b (decode r) w nd,Guarded.fork_single b (r.1,0) w nd,order]
  simp only [Guarded.forkAt,zero,visit_one,via,selectTerm,decode,zero_add,Prod.mk.injEq]
  by_cases h : Scores.decode x.1.2 + Scores.decode y.1.2 = Scores.decode r.2 <;> simp [h]

private theorem pairLine_eq (nd : b.Nodup) (r : Key) {g : V → ℕ}
    (code : r.1.g = codeL b g) (x y : Named) :
    pairLine (b.map f) (c.map f) (e.map f) r x y =
      Guarded.mark [] (forkLine (fun _ _ => True) w b c e [decode x.1] [decode y.1]
        (fun _ => x.2) (fun _ => y.2) (decode r)) := by
  have aligned (t : Named) : Targets.Aligned [zeroScore t] [(t.1.1,0)] (fun _ => t.2) := rfl
  have test : Scores.equal (Scores.plus x.1.2 y.1.2) r.2 = true ↔
      Scores.decode x.1.2 + Scores.decode y.1.2 = Scores.decode r.2 := by
    rw [Scores.equal_iff,Scores.decode_plus]
  rw [pairLine,Targets.joinLine_eq f b c w e _ _ _ _ _ _ (aligned x) (aligned y) nd
    (r.1,[]) (g := g) code,Bool.cond_eq_ite,score_test b c w e nd r x y]
  by_cases h : Scores.decode x.1.2 + Scores.decode y.1.2 = Scores.decode r.2
  · simp only [if_pos (test.mpr h),if_pos h,Targets.decodeKey,Binary.value,Nat.cast_zero]
  · simp only [if_neg (mt test.mp h),if_neg h,Guarded.mark,List.map_nil]

theorem joinLine_eq (xs ys : List Named) (rs ts : List Row)
    (i j : Row → Names) (left : Aligned xs rs i) (right : Aligned ys ts j)
    (nd : b.Nodup) (r : Key) {g : V → ℕ} (code : r.1.g = codeL b g) :
    joinLine (b.map f) (c.map f) (e.map f) xs ys r =
      Guarded.mark [] (forkLine (fun _ _ => True) w b c e rs ts i j (decode r)) := by
  let line := fun x y : Row × Names => Guarded.mark []
    (forkLine (fun _ _ => True) w b c e [x.1] [y.1] (fun _ => x.2) (fun _ => y.2) (decode r))
  calc
    _ = (xs.map decodeNamed).flatMap (fun x => (ys.map decodeNamed).flatMap (line x)) := by
      rw [joinLine,List.flatMap_map]
      apply congrArg (fun u : Named → Guarded.RowLine => xs.flatMap u)
      funext x
      change ys.flatMap _ = (ys.map decodeNamed).flatMap (line (decodeNamed x))
      rw [List.flatMap_map]
      exact congrArg (fun u : Named → Guarded.RowLine => ys.flatMap u)
        (funext fun y => pairLine_eq f b c w e nd r code x y)
    _ = _ := by
      change xs.map decodeNamed = rs.map (fun x => (x,i x)) at left
      change ys.map decodeNamed = ts.map (fun y => (y,j y)) at right
      rw [left,right,separate b c w e rs ts i j nd]
      simp only [List.flatMap_map,Function.comp_def,line,Guarded.mark,List.map_flatMap]

end
end HasseJump.CountProgram.Window.Catalog
