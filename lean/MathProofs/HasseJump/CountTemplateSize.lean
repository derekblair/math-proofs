import MathProofs.HasseJump.CountTemplate

/-! # Encoded size of a reusable separator template

At the empty prefix no product disappears. Forgetting just the masks
therefore recovers all the line and address bounds of the original plan.
-/

namespace HasseJump.CountProgram.Guarded
open Builder Sheets Frontier.Schedule HasseTreedepth Param
open Frontier.Transfer (listBudget listBudget_bound)
open Binary (pairs)

def Short (m : ℕ) (l : RowLine) : Prop := ∀ e ∈ l, e.1.length ≤ m

def Narrow (m : ℕ) (p : Program) : Prop := ∀ l ∈ p, Short m l

variable {m : ℕ} {p : Program}

theorem short_mark {a : Mask} (h : a.length ≤ m) (l : Line) : Short m (mark a l) := by
  intro e he
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp he
  exact h

private theorem add_line (h : Narrow m p) {l : RowLine} (s : Short m l) :
    Narrow m (p ++ [shift p.length l]) := by
  intro r hr
  rcases List.mem_append.mp hr with old|new
  · exact h r old
  · obtain rfl := List.mem_singleton.mp new
    intro e he
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
    exact s a ha

theorem narrow_emit {α : Type} [DecidableEq α] {f : α → RowLine} {xs : List α}
    (h : Narrow m p) (s : ∀ x, Short m (f x)) : Narrow m (emit p f xs).1 := by
  induction xs with
  | nil => exact h
  | cons x xs ih =>
    exact add_line (add_line ih (s x))
      (short_mark (a := []) (Nat.zero_le m) [(0,(emit p f xs).1.length+2)])

section Schedule
variable {V : Type} [DecidableEq V] [Fintype V] (keys : List (V × V)) (w : Weight V)

theorem short_tip (b : List V) (E : Arcs V) (r : Row) :
    Short keys.length (tip keys w b E r) := by
  intro e he
  simp only [tip] at he
  obtain ⟨a,_,mem⟩ := List.mem_flatMap.mp he
  split at mem
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
    simp [localMask,mask]
  · simp at mem

theorem narrow_buildRows (rows : Layout V) (s : Frontier.Schedule V) (E : Arcs V) (p : Program)
    (h : Narrow keys.length p) :
    Narrow keys.length (buildRows keys w rows s E p).1 := by
  induction s generalizing E p with
  | tip b =>
    rw [buildRows]
    exact narrow_emit h (short_tip keys w b E)
  | fork b ls l r il ir =>
    let U := fun x y => E x y && route ls x y
    let W := fun x y => E x y && !route ls x y
    have left := il U p h
    have right := ir W (buildRows keys w rows l U p).1 left
    simp only [buildRows]
    exact narrow_emit right (fun _ => short_mark (a := []) (Nat.zero_le _) _)

theorem narrow_build (s : Frontier.Schedule V) (E : Arcs V) (p : Program)
    (h : Narrow keys.length p) :
    Narrow keys.length (build keys w s E p).1 :=
  narrow_buildRows keys w (layout w) s E p h

end Schedule

theorem resolve_nil (l : RowLine) : resolve [] l = l.map Prod.snd := by
  induction l with
  | nil => rfl
  | cons e es ih =>
    change [e.2] ++ resolve [] es = e.2 :: es.map Prod.snd
    rw [ih,List.singleton_append]

theorem mask_size {a : Mask} (h : a.length ≤ m) : csize a ≤ listBudget m 5 := by
  apply listBudget_bound h
  rintro ⟨x,y⟩ _
  rw [csize_prod]
  have := csize_bool_le x
  have := csize_bool_le y
  omega

theorem program_size {d s : ℕ} (narrow : Narrow m p)
    (ok : Bounded (strip [] p) d) (len : (strip [] p).length ≤ s) :
    csize p ≤ listBudget s (listBudget d (listBudget m 5 + 2*s+6)) := by
  have length : (strip [] p).length = p.length := by rw [strip,List.length_map]
  apply listBudget_bound (length.ge.trans len)
  intro l hl
  obtain ⟨small,addr⟩ := ok (resolve [] l) (List.mem_map.mpr ⟨l,hl,rfl⟩)
  rw [resolve_nil,List.length_map] at small
  rw [resolve_nil] at addr
  apply listBudget_bound small
  rintro ⟨a,i,j⟩ h
  have size := mask_size (narrow l hl (a,i,j) h)
  obtain ⟨hi,hj⟩ := addr (i,j) (List.mem_map.mpr ⟨(a,i,j),h,rfl⟩)
  change i ≤ (strip [] p).length + 1 at hi
  change j ≤ (strip [] p).length + 1 at hj
  change csize a + (i + 1 + (j + 1) + 1) + 1 ≤ _
  omega

def limit (n k : ℕ) :=
  let a := capacity k
  let s := lines n a
  let g := listBudget (n*n) 5
  (n+1) + (g + (listBudget s (listBudget (operands a) (g+2*s+6)) +
    listBudget a (s+5) + 1) + 1) + 1

noncomputable def templateBudget (P : Poset) := limit P.code.N (bagBound P)

theorem template_size (P : Poset) (v : Weight (Fin P.code.N)) :
    csize (prepare P v) ≤ templateBudget P := by
  obtain ⟨hg,n,hn,h⟩ := selected_size P
  let k := bagBound P
  let C := coversB P.code.rel
  let keys := pairs P.code.N
  let b := build keys v (selected P) C []
  have size : keys.length = P.code.N * P.code.N := by
    simp only [keys,pairs,List.length_product,List.length_finRange]
  have root : csize (rootMask keys C) ≤ listBudget (P.code.N * P.code.N) 5 := by
    apply mask_size
    simp [rootMask,mask,size]
  have narrow : Narrow (P.code.N * P.code.N) b.1 := by
    rw [← size]
    exact narrow_build keys v (selected P) C [] (by simp [Narrow])
  have bk : 5*(Frontier.Transfer.Traversal.guess P.code+1)+1 ≤ k := by
    unfold k bagBound
    omega
  have empty : Bounded (strip [] []) (operands (capacity k)) := by simp [Bounded,strip]
  have bound := assemble_bounds (fixes (keys.zip []).reverse) v (selected P) C
    (strip [] []) h bk empty
  rw [← read_build keys v [] (selected P) C []] at bound
  have ok : Bounded (strip [] b.1) (operands (capacity k)) := bound.1
  have len : (strip [] b.1).length ≤ lines P.code.N (capacity k) := by
    have le : (strip [] b.1).length ≤ 0 + lines n (capacity k) := bound.2
    rw [Nat.zero_add] at le
    exact le.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (by omega)))
  have prog := program_size narrow ok len
  have rows := layout_length v (selected P) C ((root_size h).trans bk)
  have flags := flag_size len (layout v (selected P) C) rows b.2
    (fun r => decide (r.2 = (baseline P v : ℤ)))
  simp only [addr,strip,List.length_map] at flags
  simp only [prepare,templateBudget,limit,csize_prod,csize_nat]
  exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right
    (Nat.add_le_add root (Nat.add_le_add_right (Nat.add_le_add prog flags) 1)) 1) _) 1

end HasseJump.CountProgram.Guarded
