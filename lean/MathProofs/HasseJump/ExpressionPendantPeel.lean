import MathProofs.HasseJump.ExpressionCoreGridBase
import MathProofs.HasseJump.ExpressionForestPeelProof

/-! # The path is found by the ordinary leaf scan

Each grid vertex keeps two neighbours. Every remaining path vertex
except the current tip keeps both a predecessor and a successor, where
the predecessor of the first path vertex is the corner. Thus the scan
has no tie to break before it has exhausted the path.
-/

namespace HasseJump.Clique.Search.Pendant
open HasseTreedepth Param
open Profiles (target)
open Cores.Traces.Grid (Tail)

def extras {n N : ℕ} (w : Fin n → Fin N) :=
  ((List.finRange n).drop 4).reverse.map (fun i => (w i).val)

theorem extras_length {n N : ℕ} (w : Fin n → Fin N) : (extras w).length = n - 4 := by
  simp [extras]

variable {m n N : ℕ}

private def above (w : Fin n → Fin N) (k : ℕ) :=
  ((List.finRange n).drop k).reverse.map (fun i => (w i).val)

private theorem drop_mem (k : ℕ) (i : Fin n) :
    i ∈ (List.finRange n).drop k ↔ k ≤ i.val := by
  rw [List.mem_drop_iff_getElem]
  constructor
  · rintro ⟨j,_,h⟩
    rw [List.getElem_finRange] at h
    have eq : k + j = i.val := congrArg Fin.val h
    omega
  · intro h
    refine ⟨i.val-k,by rw [List.length_finRange]; omega,?_⟩
    rw [List.getElem_finRange]
    apply Fin.ext
    change k + (i.val-k) = i.val
    omega

theorem extras_iff (w : Fin n → Fin N) (x : Fin N) :
    x.val ∈ extras w ↔ ∃ i : Fin n, 4 ≤ i.val ∧ w i = x := by
  simp only [extras,List.mem_map,List.mem_reverse,drop_mem,Fin.val_inj]

theorem extras_take_iff (w : Fin n → Fin N) (k : ℕ) (x : Fin N) :
    x.val ∈ (extras w).take (n-k) ↔ ∃ i : Fin n, 4 ≤ i.val ∧ k ≤ i.val ∧ w i = x := by
  rw [extras,← List.map_take,List.take_reverse,List.length_drop,List.length_finRange,
    List.drop_drop]
  simp only [List.mem_map,List.mem_reverse,drop_mem,Fin.val_inj]
  refine exists_congr fun i => ?_
  rw [← and_assoc]
  exact and_congr (by omega) Iff.rfl

private theorem above_next (w : Fin n → Fin N) (i : Fin n) :
    above w i.val = above w (i.val+1) ++ [(w i).val] := by
  have le : i.val < (List.finRange n).length := by rw [List.length_finRange]; exact i.isLt
  have eq : (List.finRange n)[i.val] = i := List.getElem_finRange le
  simp only [above,List.drop_eq_getElem_cons le,eq,List.reverse_cons,List.map_append,
    List.map_cons,List.map_nil]

private def liveAt (i : Fin n) : ((Fin m × Fin m) ⊕ Fin n) → Prop
  | .inl _ => True
  | .inr j => j.val ≤ i.val

private theorem remains_at (f : ((Fin m × Fin m) ⊕ Fin n) ≃ Fin N) (i : Fin n)
    (x : (Fin m × Fin m) ⊕ Fin n) :
    (f x).val ∉ above (fun j => f (.inr j)) (i.val+1) ↔ liveAt i x := by
  simp only [above,List.mem_map,List.mem_reverse,drop_mem,Fin.val_inj,f.injective.eq_iff]
  cases x with
  | inl a => simp [liveAt]
  | inr j =>
    simp only [liveAt,Sum.inr.injEq,exists_eq_right]
    omega

private theorem shift (hm : 3 ≤ m) (i : Fin m) :
    ∃ j : Fin m, i.val + 1 = j.val ∨ j.val + 1 = i.val := by
  by_cases h : i.val = 0
  · exact ⟨⟨1,by omega⟩,.inl (by simp [h])⟩
  · exact ⟨⟨i.val-1,by omega⟩,.inr (by simp only; omega)⟩

private theorem unique_tip (hm : 3 ≤ m) (i : Fin n) (x : (Fin m × Fin m) ⊕ Fin n) :
    (liveAt i x ∧ ∀ y, liveAt i y → ∀ z, liveAt i z → Tail x y → Tail x z → y = z) ↔
      x = .inr i := by
  constructor
  · rintro ⟨live,one⟩
    rcases x with ⟨a,b⟩ | j
    · obtain ⟨c,hc⟩ := shift hm a
      obtain ⟨d,hd⟩ := shift hm b
      have eq := one (.inl (c,b)) trivial (.inl (a,d)) trivial
        (.inr ⟨rfl,hc⟩) (.inl ⟨rfl,hd⟩)
      have bad : c = a := congrArg Prod.fst (Sum.inl.inj eq)
      omega
    change j.val ≤ i.val at live
    by_cases e : j.val = i.val
    · exact congrArg Sum.inr (Fin.ext e)
    let s : Fin n := ⟨j.val+1,by omega⟩
    have nextLeaf := one (.inr s) (show s.val ≤ i.val by dsimp [s]; omega)
    by_cases zero : j.val = 0
    · let o : Fin m := ⟨0,by omega⟩
      have eq := nextLeaf (.inl (o,o)) trivial (.inl rfl) ⟨rfl,rfl,zero⟩
      contradiction
    let t : Fin n := ⟨j.val-1,by omega⟩
    have eq := nextLeaf (.inr t) (show t.val ≤ i.val by dsimp [t]; omega)
      (.inl rfl) (.inr (by dsimp [t]; omega))
    have bad : j.val + 1 = j.val - 1 := congrArg Fin.val (Sum.inr.inj eq)
    omega
  · rintro rfl
    refine ⟨le_rfl,?_⟩
    intro y hy z hz a b
    cases y <;> cases z <;>
      simp only [Tail,liveAt,Sum.inl.injEq,Sum.inr.injEq,Prod.ext_iff,Fin.ext_iff,
        reduceCtorEq] at hy hz a b ⊢ <;> omega

section
variable {p : Poset} (f : ((Fin m × Fin m) ⊕ Fin n) ≃ Fin p.code.N)
  (adj : ∀ x y, target false p (f x) (f y) ↔ Tail x y) (hm : 3 ≤ m)
include adj hm

private theorem tip_iff (i : Fin n) (x : (Fin m × Fin m) ⊕ Fin n) :
    (f x).val ∈ Woods.choices p (above (fun j => f (.inr j)) (i.val+1)) ↔ x = .inr i := by
  rw [Woods.choices,List.mem_filter,Woods.mem_live,Woods.leaf_iff p _ (f x),
    remains_at f i x,and_iff_right (f x).isLt,← unique_tip hm i x]
  apply and_congr_right
  intro _
  constructor
  · intro h y hy z hz a b
    exact f.injective (h _ ((remains_at f i y).mpr hy) _ ((remains_at f i z).mpr hz)
      ((adj _ _).mpr a) ((adj _ _).mpr b))
  · intro h y hy z hz a b
    obtain ⟨u,rfl⟩ := f.surjective y
    obtain ⟨v,rfl⟩ := f.surjective z
    exact congrArg f (h _ ((remains_at f i u).mp hy) _ ((remains_at f i v).mp hz)
      ((adj _ _).mp a) ((adj _ _).mp b))

private theorem peel_step (i : Fin n) :
    Woods.advance p (above (fun j => f (.inr j)) (i.val+1)) =
      above (fun j => f (.inr j)) i.val := by
  let w := fun j => f (.inr j)
  let gone := above w (i.val+1)
  have hit : (w i).val ∈ Woods.choices p gone := (tip_iff (p := p) f adj hm i (.inr i)).mpr rfl
  have only (j : ℕ) (hj : j ∈ Woods.choices p gone) : j = (w i).val := by
    have bound := ((Woods.mem_live p gone j).mp (List.mem_filter.mp hj).1).1
    obtain ⟨x,hx⟩ := f.surjective ⟨j,bound⟩
    have eq : (f x).val = j := congrArg Fin.val hx
    have out := (tip_iff (p := p) f adj hm i x).mp (eq.symm ▸ hj)
    exact eq.symm.trans (congrArg (fun y => (f y).val) out)
  change Woods.advance p gone = above w i.val
  rw [above_next w i]
  cases e : Woods.choices p gone with
  | nil => rw [e] at hit; contradiction
  | cons j js =>
    have head := only j (by rw [e]; exact List.mem_cons_self)
    change Woods.advance p gone = gone ++ [(w i).val]
    simp [Woods.advance,e,head]

theorem peel_path :
    (List.finRange n).reverse.map (fun i => (f (.inr i)).val) <+: Woods.order p := by
  let w := fun i => f (.inr i)
  have scan (t : ℕ) (le : t ≤ n) : (Woods.advance p)^[t] [] = above w (n-t) := by
    induction t with
    | zero =>
      have empty : (List.finRange n).drop n = [] := List.drop_eq_nil_of_le
        (by rw [List.length_finRange])
      simp [above,empty]
    | succ t ih =>
      let i : Fin n := ⟨n-(t+1),by omega⟩
      have eq : n - t = i.val + 1 := by dsimp [i]; omega
      rw [Function.iterate_succ_apply',ih (by omega),eq]
      exact peel_step (p := p) f adj hm i
  have all : (Woods.advance p)^[n] [] =
      (List.finRange n).reverse.map (fun i => (f (.inr i)).val) := by
    rw [scan n le_rfl,Nat.sub_self,above,List.drop_zero]
  have le : n ≤ p.code.N := by
    have inj : Function.Injective w := fun _ _ e => Sum.inr.inj (f.injective e)
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective w inj
  obtain ⟨xs,eq,_⟩ := Woods.suffix p (p.code.N-n) ((Woods.advance p)^[n] [])
  rw [← Function.iterate_add_apply,Nat.sub_add_cancel le,all] at eq
  exact ⟨_,eq.symm⟩

theorem peel : extras (fun i => f (.inr i)) <+: Woods.order p :=
  (List.IsPrefix.map (fun i => (f (.inr i)).val)
    (List.drop_suffix 4 (List.finRange n)).reverse).trans (peel_path (p := p) f adj hm)

end

end HasseJump.Clique.Search.Pendant
