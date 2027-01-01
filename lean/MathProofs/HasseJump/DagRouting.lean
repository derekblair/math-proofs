import MathProofs.HasseJump.DagOccupied

/-! # Two passes through the spare bank

Use any row of the old name as a representative. Stability makes
the result independent of the order of the rows in the frame.
-/
namespace HasseJump.Clique.Slots.Syntax.Shortcut
open HasseTreedepth Param
open Orientation (Frame Displays)
open Dag (Label used pass stage)

def moves (ks : List ℕ) (f : ℕ → ℕ) : Tape :=
  ks.reverse.map fun i => (3,i,f i)

def reroute (n : ℕ) (b : Bool) (us vs : Frame) : Tape :=
  moves (occupied n us) (fun i => atVertex vs (witness us i)) ++
    moves (occupied n vs) (fun i => i + (1+b.toNat))

variable {n k : ℕ} {us vs : Frame}
  {w : Term (Fin n) (Label (Fin k))}

private theorem paints_code (ks : List (Label (Fin k))) (f : Label (Fin k) → Label (Fin k))
    (g : ℕ → ℕ) (ok : ∀ i ∈ ks, i ≠ f i ∧ g (code i) = code (f i)) :
    encode Fin.val code (Term.paints f ks w) =
      encode Fin.val code w ++ moves (ks.map code) g := by
  induction ks with
  | nil => simp [Term.paints,moves]
  | cons i ks ih =>
    obtain ⟨ne,eq⟩ := ok i List.mem_cons_self
    simp only [Term.paints,ite_eq_right ne]
    rw [encode,ih (fun j m => ok j (List.mem_cons_of_mem i m))]
    simp only [moves,List.map_cons,List.reverse_cons,List.map_append,List.map_nil,
      List.append_assoc,eq]

private theorem pass_code (h : Displays code w us) (f : Label (Fin k) → Label (Fin k))
    (g : ℕ → ℕ) (ok : ∀ x ∈ w.verts,
      w.color x ≠ f (w.color x) ∧ g (code (w.color x)) = code (f (w.color x))) :
    encode Fin.val code (pass (List.finRange n) f w) =
      encode Fin.val code w ++ moves (occupied n us) g := by
  rw [occupied_eq h,pass]
  apply paints_code
  intro i hi
  obtain ⟨x,m,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hi)
  exact ok x (of_decide_eq_true (List.mem_filter.mp m).2)

private theorem transfer {v : Term (Fin n) (Label (Fin k))}
    (h : Displays code w us) (after : Displays code v vs) (f : Label (Fin k) → Label (Fin k))
    (ok : Dag.Moved w v f) (x : Fin n) (hx : x ∈ w.verts) :
    atVertex vs (witness us (code (w.color x))) = code (f (w.color x)) := by
  obtain ⟨y,hy,eq⟩ := h.origin _ (witness_mem (h.has x hx))
  have c : w.color y = w.color x := code_injective (congrArg Prod.snd eq)
  have vmem : y ∈ v.verts := by rw [ok.support]; exact hy
  have idy : y.val = witness us (code (w.color x)) := congrArg Prod.fst eq
  rw [← idy,atVertex_eq after vmem,ok.colors y hy,c]

variable {P : PosetCode} {t : Term (Fin P.N) (Fin k)}
  {u : Term (Fin P.N) (Label (Fin k))}

theorem assign_code (base : Displays Fin.val t vs) (old : Displays code u us)
    (ready : Dag.Pending P.rel t u) (b : Bool) :
    encode Fin.val code (Dag.assign (List.finRange P.N) P.rel t b u) =
      encode Fin.val code u ++ reroute P.N b us (decorate (config P k) 0 vs) := by
  let xs := List.finRange P.N
  have all : ∀ x, x ∈ xs := by simp [xs]
  let f := Dag.lookup xs u (Dag.profile P.rel t)
  let v := pass xs (stage f) u
  have moved : Dag.Moved u v (stage f) := Dag.pass_spec all _ (Dag.stage_idem f) ready.valid
  have live (x) (hx : x ∈ u.verts) : (u.color x).1 ≠ none :=
    ready.live x (ready.support ▸ hx)
  have result (x) (hx : x ∈ u.verts) :
      v.color x = (none,Dag.profile P.rel t x) := by
    rw [moved.colors x hx,stage]
    cases e : (u.color x).1 with
    | none => exact (live x hx e).elim
    | some _ =>
      change (none,f (u.color x)) = _
      have same : ∀ x ∈ u.verts, ∀ y ∈ u.verts,
          u.color x = u.color y → Dag.profile P.rel t x = Dag.profile P.rel t y := by
        rw [ready.support]
        exact ready.same
      exact congrArg (Prod.mk (none : Option Bool))
        (Dag.lookup_eq (w := u) (name := Dag.profile P.rel t) all same hx)
  have after : Displays code v (decorate (config P k) 0 vs) := by
    refine base.transform (u := v) code (name (config P k) vs 0)
      (moved.support.trans ready.support) ?_
    intro x hx
    rw [result x (by rw [ready.support]; exact hx)]
    exact (name_eq (P := P) base x none).symm
  have first := pass_code old (stage f) (fun i => atVertex (decorate (config P k) 0 vs)
      (witness us i)) (by
    intro x hx
    refine ⟨?_,transfer old after _ moved x hx⟩
    rw [← moved.colors x hx,result x hx]
    exact fun e => live x hx (congrArg Prod.fst e))
  have last := pass_code after (Dag.place b) (fun i => i + (1+b.toNat)) (by
    intro x hx
    rw [result x (by rw [← moved.support]; exact hx)]
    constructor
    · simp [Dag.place]
    · simp only [code,pack,Dag.place,tag,Nat.add_zero])
  change encode Fin.val code (pass xs (Dag.place b) v) = _
  rw [last]
  change encode Fin.val code (pass xs (stage f) u) ++ _ = _
  rw [first,List.append_assoc] <;> rfl

end HasseJump.Clique.Slots.Syntax.Shortcut
