import MathProofs.HasseJump.SlotTransitions
import MathProofs.HasseJump.SlotSyntaxCompiler

/-! # From postorder code to a signed packet

Every stack frame is rebased against the plan at its own creation.
The final labels use the root offset and need no tree reconstruction.
-/
namespace HasseJump.Clique.Slots.Syntax.Compiler
open Extrema Extrema.Program CountProgram CountProgram.Builder Finset
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V] [Fintype V] {t : Term V ℕ} {k : ℕ}

theorem run_term [Nonempty V] (ok : t.Valid) (fresh : Irredundant t)
    (small : BoundedColours k t) (b : Bool) (p : Plan) (base : Keeps [] p)
    (fs : List Frame) (ts : Tags) :
    Done t b p fs ((tagged t b).foldl (step rules k (Fintype.card V)) (p,fs,ts)) := by
  induction t generalizing b p fs ts with
  | empty i =>
    let a := fs.getD 0 emptyFrame
    refine finish_node (b := b) base ok small (0,i,0) a a fs ?_ ?_
    · simp [outputSet,used,Term.verts]
    · intro u
      have h := atomic_row (Term.empty (V := V) i) b base
        (by simp [Term.verts]) (fun _ _ e => e) u
      rw [Term.verts,card_empty] at h
      exact h
  | leaf x i =>
    let a := fs.getD 0 emptyFrame
    refine finish_node (b := b) base ok small (1,i,0) a a fs ?_ ?_
    · simp [outputSet,used,Term.verts,Term.color]
    · intro u
      have h := atomic_row (Term.leaf x i) b base
        (by simp [Term.verts]) (fun _ _ e => e) u
      rw [Term.verts,card_singleton] at h
      exact h
  | fork l r il ir =>
    obtain ⟨q,m,left,keepL,hl⟩ := il ok.1 fresh.1 small.1 false p base fs ts
    obtain ⟨w,s,right,keepR,hr⟩ := ir ok.2.1 fresh.2 small.2 true q (base.trans keepL)
      (frame l m :: fs) (Labels q l false m)
    rw [tagged,List.foldl_append,List.foldl_append,left,right]
    have both := keepL.trans keepR
    have old : Stored w l false m := fun u hu => (hl u hu).keep keepR
    refine Done.before ?_ both
    refine finish_node (b := b) (base.trans both) ok small (2,0,0) (frame l m) (frame r s) fs
      ?_ (fork_row ok old hr b)
    change (used l).toList.toFinset ∪ (used r).toList.toFinset = _
    rw [toList_toFinset,toList_toFinset,used_union ok]
  | paint i j t ih =>
    obtain ⟨q,m,out,keep,h⟩ := ih ok fresh small.1 b p base fs ts
    rw [tagged,List.foldl_append,out]
    refine Done.before ?_ keep
    refine finish_node (b := b) (base.trans keep) ok small (3,i,j) (frame t m) (frame t m) fs
      ?_ (paint_row (base.trans keep) h i j)
    change (used t).toList.toFinset.image (Term.recode i j) = _
    rw [toList_toFinset,used,image_image,used,Term.verts]
    rfl
  | link i j t ih =>
    obtain ⟨q,m,out,keep,h⟩ := ih ok.1 fresh.1 small b p base fs ts
    rw [tagged,List.foldl_append,out]
    refine Done.before ?_ keep
    refine finish_node (b := b) (base.trans keep) ok small (4,i,j) (frame t m) (frame t m) fs
      ?_ (link_row (base.trans keep) h fresh)
    change (used t).toList.toFinset = _
    rw [toList_toFinset]
    rfl

theorem read_labels [Nonempty V] (ok : t.Valid) {p : Plan} {m : ℕ}
    (h : Stored p t false m) (j : ℕ) :
    Reads p (flags (Labels p t false m) j) (table t (fun _ _ => False) false)
      (fun u => if u.2 = j then 1 else 0) := by
  let wire := fun z : Row × ℤ =>
    (addr p (locate m (layout t false) z.1).1,decide (z.1.2 = j))
  have same : table t (fun _ _ => False) false =
      rowsOf (layout t false) (valueAt t false) := by
    rw [table,build_total ok]
    rfl
  rw [same,rowsOf]
  refine ⟨wire,?_,?_⟩
  · simp only [wire,flags,Labels,List.map_map,Function.comp_def]
  · intro z hz
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hz
    exact ⟨(h u hu).1.2,by simp [wire]⟩

abbrev emitter : Emitter := compile rules

theorem bins_eq_prepare {E : V → V → Bool}
    (pres : t.Presents true (fun x y => E x y = true))
    (fresh : Irredundant t) (small : BoundedColours k t)
    (d : V → ℕ) (hd : ∀ x y, E x y = true → d x < d y) :
    let z := emitter (k,anonymous id t)
    z.1 = Fintype.card V ∧ (bins z).map Binary.value = (bins (prepare t)).map Binary.value := by
  unfold emitter compile
  rw [annotate_eq pres]
  dsimp only
  by_cases h : Nonempty V
  · letI : Nonempty V := h
    have ne : Fintype.card V ≠ 0 := Nat.ne_of_gt Fintype.card_pos
    obtain ⟨q,m,e,_,stored⟩ := run_term pres.1 fresh small false [] (Keeps.refl []) [] []
    rw [run,decide_eq_false ne,Bool.cond_false,e]
    refine ⟨rfl,?_⟩
    rw [bins_ranked pres d hd,bins_eq,List.map_map]
    apply List.map_congr_left
    intro j _
    exact CountProgram.expression pres d hd j (read_labels pres.1 stored j)
  · letI : IsEmpty V := ⟨fun x => h ⟨x⟩⟩
    rw [run,Fintype.card_eq_zero,prepare,dite_eq_right h]
    exact ⟨rfl,rfl⟩

theorem compiles : Compiles emitter := by
  intro W K _ _ _ u E pres fresh d hd k c inj lim
  obtain ⟨size,vals⟩ := bins_eq_prepare (number_presents inj pres) (number_fresh inj fresh)
    (numbered_bound lim u) d hd
  rw [number_code] at size vals
  exact ⟨size,vals.trans (bins_ranked (number_presents inj pres) d hd)⟩

theorem correct : Correct (reduced emitter) := reduced_correct compiles

end
end HasseJump.Clique.Slots.Syntax.Compiler
