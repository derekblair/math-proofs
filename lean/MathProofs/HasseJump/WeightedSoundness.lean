import MathProofs.HasseJump.WeightedSheet
import MathProofs.HasseJump.WeightedBounds

/-! # Every surviving cell has a parse with zero debit -/

namespace HasseJump.Clique.Verifier.Weighted.Ties
open Finset
open SignedDecisions (clip)

variable {V K : Type}

private theorem unpack {A B : Type} {s : Sheet A} {u : Sheet B} {x : List Bool × A × B}
    (hx : x ∈ Block.concat s u) : ∃ a ∈ s, ∃ b ∈ u, Block.pack (a,b) = x := by
  classical
  rw [Block.concat] at hx
  obtain ⟨⟨a,b⟩,m,rfl⟩ := mem_image.mp hx
  exact ⟨a,(mem_product.mp m).1,b,(mem_product.mp m).2,rfl⟩

variable [DecidableEq V] [DecidableEq K] [Fintype K]
  {xs : List V} {ks : List K} {w : V × V → ℤ} {t : Term V K} {bits : List Bool}
  {z : Row V K}

private theorem previous {s : Sheet (Cell V K)} {best : Finset (Row V K)}
    {g : Row V K → Row V K}
    (h : (bits,some z) ∈ Block.relabel (advance best g) s) :
    ∃ a, (bits,some a) ∈ s ∧ g a ∈ best ∧ g a = z := by
  letI : DecidableEq (Cell V K) := Classical.typeDecidableEq _
  rw [Block.relabel] at h
  obtain ⟨⟨u,c⟩,m,e⟩ := mem_image.mp h
  cases c with
  | none => simp [advance] at e
  | some a =>
    by_cases good : g a ∈ best
    · simp only [advance,if_pos good,Prod.mk.injEq,Option.some.injEq] at e
      exact ⟨a,e.1 ▸ m,good,e.2⟩
    · simp [advance,good] at e

private theorem merge_some {l r : Term V K} {best : Finset (Row V K)}
    {a b : Cell V K} {p q : Panel K}
    (eq : merge xs w l r best ((a,b),p,q) = some z) :
    ∃ x y, a = some x ∧ b = some y ∧ z ∈ best ∧
      toll (debit w) l r x.1.2 y.1.2 p q = 0 ∧ joinRow xs (clip w) l r x y p q = z := by
  cases a with
  | none => simp [merge] at eq
  | some x =>
    cases b with
    | none => simp [merge] at eq
    | some y =>
      simp only [merge] at eq
      split at eq
      · rename_i good
        have e := Option.some.inj eq
        exact ⟨x,y,rfl,rfl,e ▸ good.1,good.2,e⟩
      · contradiction

theorem trace_cell (m : (bits,some z) ∈ sheet xs ks w t) :
    z ∈ table xs (clip w) t ∧ ∃ (X : Type) (f : X → V) (s : Script K X),
      Spells ks t bits X f s ∧ Charges xs w t X f s z 0 := by
  letI : DecidableEq (Cell V K) := Classical.typeDecidableEq _
  letI : DecidableEq (Panel K) := Classical.typeDecidableEq _
  induction t generalizing bits z with
  | empty i =>
    rw [sheet,Counter.choices] at m
    obtain ⟨_,_,e⟩ := mem_image.mp m
    simp only [Prod.mk.injEq,Option.some.injEq] at e
    obtain ⟨rfl,rfl⟩ := e
    exact ⟨mem_singleton_self _,_,_,_,.empty i,.empty i,.empty i⟩
  | leaf v i =>
    rw [sheet,Counter.choices] at m
    obtain ⟨⟨a,b⟩,_,e⟩ := mem_image.mp m
    simp only [flags,Prod.mk.injEq,Option.some.injEq] at e
    obtain ⟨rfl,rfl⟩ := e
    rw [table]
    exact ⟨mem_image.mpr ⟨(a,b),mem_univ _,rfl⟩,_,_,_,.leaf v i a b,.leaf v i a b,.leaf v i a b⟩
  | paint i j t ih =>
    rw [sheet] at m
    obtain ⟨a,ma,kept,rfl⟩ := previous m
    obtain ⟨_,X,f,s,parse,h⟩ := ih ma
    exact ⟨kept,X,f,_,.paint i j parse,.paint i j h.gain,.paint i j h.loss⟩
  | link i j t ih =>
    rw [sheet] at m
    obtain ⟨a,ma,kept,rfl⟩ := previous m
    obtain ⟨_,X,f,s,parse,h⟩ := ih ma
    exact ⟨kept,X,f,_,.link i j parse,.link i j h.gain,.link i j h.loss⟩
  | fork l r il ir =>
    rw [sheet,Block.relabel] at m
    obtain ⟨input,hin,e⟩ := mem_image.mp m
    obtain ⟨ab,hab,pq,hpq,rfl⟩ := unpack hin
    obtain ⟨⟨u,a⟩,ha,⟨v,b⟩,hb,rfl⟩ := unpack hab
    obtain ⟨i,hi,j,hj,rfl⟩ := unpack hpq
    rw [Counter.panels,Counter.choices] at hi hj
    obtain ⟨p,_,rfl⟩ := mem_image.mp hi
    obtain ⟨q,_,rfl⟩ := mem_image.mp hj
    simp only [Block.pack,id_eq,Prod.mk.injEq] at e
    obtain ⟨rfl,eq⟩ := e
    obtain ⟨x,y,rfl,rfl,kept,zero,rfl⟩ := merge_some eq
    obtain ⟨_,X,f,s,pl,hl⟩ := il ha
    obtain ⟨_,Y,g,d,pr,hr⟩ := ir hb
    refine ⟨kept,_,_,_,.fork p q pl pr,.fork p q hl.gain hr.gain,?_⟩
    have loss := Draw.fork p q hl.loss hr.loss
    simp only [joinRow,zero,Nat.add_zero] at loss
    exact loss

theorem rows_bound [Fintype V] (xs : List V) {ks : List K} (w : V × V → ℤ)
    (t : Term V K) (all : ∀ i, i ∈ ks) (p : List Bool) :
    ((book xs ks w t).query p).card ≤ limit (Fintype.card V) (Fintype.card K) + 1 := by
  let a := book xs ks w t
  let best := table xs (clip w) t
  have sub : (a.query p).image Prod.fst ⊆ insert none (best.image some) := by
    intro u hu
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    obtain ⟨bits,m⟩ := (accounts xs w all t).stored hx
    cases e : x.1 with
    | none => exact mem_insert_self _ _
    | some z =>
      rw [e] at m
      exact mem_insert_of_mem (mem_image_of_mem some (trace_cell m).1)
  have le := card_le_card sub
  rw [card_image_of_injOn (a.unique p)] at le
  exact le.trans ((card_insert_le _ _).trans
    (Nat.succ_le_succ (card_image_le.trans (table_bound xs (clip w) t))))

end HasseJump.Clique.Verifier.Weighted.Ties
