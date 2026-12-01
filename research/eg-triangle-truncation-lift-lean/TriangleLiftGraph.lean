import TriangleLift
import Mathlib.Combinatorics.SimpleGraph.Basic


namespace TriangleLift

theorem cycleWord_map {V W : Type*} {A : V → V → Prop} {B : W → W → Prop}
    {l : List V} (h : CycleWord A l) (f : V → W) (hf : Function.Injective f)
    (hm : ∀ {x y}, A x y → B (f x) (f y)) : CycleWord B (l.map f) := by
  obtain ⟨hl,hn,hc,he⟩ := h
  refine ⟨by simpa using hl, hn.map hf, (List.isChain_map f).mpr (hc.imp (fun {_ _} q => hm q)), ?_⟩
  rw [List.getLast?_map,List.head?_map]
  intro x hx y hy
  obtain ⟨u,hu,rfl⟩ := Option.mem_map.mp hx
  obtain ⟨v,hv,rfl⟩ := Option.mem_map.mp hy
  exact hm (he u hu v hv)

theorem prev_ne_next (n : ℕ) (i : Fin (n+3)) :
    (finRotate (n+3)).symm i ≠ finRotate (n+3) i := by
  intro he
  have ee := congrArg (finRotate (n+3)) he
  rw [Equiv.apply_symm_apply,finRotate_apply,finRotate_apply,add_assoc] at ee
  have et : (1 : Fin (n+3)) + 1 = 0 := by
    apply add_left_cancel (a:=i)
    rw [add_zero,← ee]
  have ev := congrArg Fin.val et
  rw [Fin.val_add,Fin.val_one] at ev
  simp [Nat.mod_eq_of_lt (show 2<n+3 by omega)] at ev

theorem indexed_word (n : ℕ) (R : Fin (n+3) → Fin (n+3) → Prop)
    (hR : ∀ i, R i (finRotate (n+3) i)) :
    CycleWord R (List.finRange (n+3)) := by
  refine ⟨by simp,List.nodup_finRange _,?_,?_⟩
  · apply List.isChain_iff_getElem.mpr
    intro i hi
    simp only [List.length_finRange] at hi
    rw [List.getElem_finRange,List.getElem_finRange]
    have he := finRotate_of_lt (show i<n+2 by omega)
    have hs := hR ⟨i,by omega⟩
    rw [he] at hs
    exact hs
  · have hf : (List.finRange (n+3)).head? = some (0 : Fin (n+3)) := by
      rw [List.head?_eq_getElem?,List.getElem?_eq_getElem (by simp),List.getElem_finRange]
      rfl
    have hl : (List.finRange (n+3)).getLast? = some (Fin.last (n+2)) := by
      rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem (by simp),List.getElem_finRange]
      congr 1
      apply Fin.ext
      simp [Fin.val_last]
    rw [hl,hf]
    intro u hu v hv
    have hU : u = Fin.last (n+2) := (Option.mem_some_iff.mp hu).symm
    have hV : v = 0 := (Option.mem_some_iff.mp hv).symm
    subst u; subst v
    simpa only [finRotate_last] using hR (Fin.last (n+2))

/-- A conventional cyclic indexing of the simple core cycle, with ports assigned
only by the truncation map. Distinct ports on marked incident neighbors and zero
ports on unmarked incident neighbors supply all required local endpoint facts. -/
theorem indexed_lift_interval {V : Type*} (A : V → V → Prop) (M : V → Bool)
    (port : V → V → Fin 3) (n : ℕ) (e : Fin (n+3) ↪ V)
    (symm : ∀ {u v}, A u v → A v u)
    (hE : ∀ i, A (e i) (e (finRotate (n+3) i)))
    (hmarked : ∀ v, M v = true → ∀ {x y}, A v x → A v y →
      port v x = port v y → x = y)
    (hunmarked : ∀ v, M v = false → ∀ {w}, A v w → port v w = 0)
    (k : ℕ) (hk : k ≤ (List.finRange (n+3)).countP (fun i => M (e i))) :
    ∃ W : List (V × Fin 3), CycleWord (TruncArc A M port) W ∧
      W.length = n+3 + (List.finRange (n+3)).countP (fun i => M (e i)) + k := by
  let ρ := finRotate (n+3)
  let P (i j : Fin (n+3)) := port (e i) (e j)
  let I (i : Fin (n+3)) := P i (ρ.symm i)
  let O (i : Fin (n+3)) := P i (ρ i)
  let A' (i j : Fin (n+3)) := A (e i) (e j)
  let M' (i : Fin (n+3)) := M (e i)
  have hp (i : Fin (n+3)) : A (e i) (e (ρ.symm i)) := by
    have ha : A (e (ρ.symm i)) (e (ρ (ρ.symm i))) := hE (ρ.symm i)
    rw [Equiv.apply_symm_apply] at ha
    exact symm ha
  have hin (i : Fin (n+3)) (h : M' i = false) : I i = O i := by
    exact (hunmarked (e i) h (hp i)).trans (hunmarked (e i) h (hE i)).symm
  have hne (i : Fin (n+3)) (h : M' i = true) : I i ≠ O i := by
    intro he
    exact prev_ne_next n i (e.injective (hmarked (e i) h (hp i) (hE i) he))
  have hword := indexed_word n (fun i j => A' i j ∧ O i = P i j ∧ I j = P j i) (by
    intro i
    refine ⟨hE i,rfl,?_⟩
    change P (ρ i) (ρ.symm (ρ i)) = P (ρ i) i
    rw [Equiv.symm_apply_apply])
  obtain ⟨W,hW,hLen⟩ := lift_interval A' M' P I O _ hin hne hword k hk
  let g (x : Fin (n+3) × Fin 3) := (e x.1, x.2)
  have hgi : Function.Injective g := by
    intro x y h
    exact Prod.ext (e.injective (congrArg Prod.fst h)) (congrArg (fun p : V × Fin 3 => p.2) h)
  have hgA {x y : Fin (n+3) × Fin 3} (h : TruncArc A' M' P x y) :
      TruncArc A M port (g x) (g y) := by
    rcases h with ⟨h₁,h₂,h₃⟩|h
    · exact Or.inl ⟨congrArg e h₁,h₂,h₃⟩
    · exact Or.inr h
  exact ⟨W.map g, cycleWord_map hW g hgi (fun {_ _} h => hgA h), by simpa using hLen⟩

#print axioms indexed_lift_interval
end TriangleLift

namespace TriangleLift

def truncatedGraph {V : Type*} (G : SimpleGraph V) (M : V → Bool)
    (port : V → V → Fin 3) : SimpleGraph (V × Fin 3) where
  Adj := TruncArc G.Adj M port
  symm := by
    constructor
    intro x y h
    rcases h with ⟨e,hm,hne⟩ | ⟨ha,hx,hy⟩
    · exact Or.inl ⟨e.symm,e ▸ hm,hne.symm⟩
    · exact Or.inr ⟨ha.symm,hy,hx⟩
  loopless := by
    constructor
    intro x h
    rcases h with ⟨_,_,hne⟩ | ⟨ha,_,_⟩
    · exact hne rfl
    · exact G.loopless.irrefl _ ha

/-- Triangle truncation of an undirected simple graph: an indexed core cycle
gives every integer in its lift interval as a simple expanded cycle. -/
theorem graph_lift_interval {V : Type*} (G : SimpleGraph V) (M : V → Bool)
    (port : V → V → Fin 3) (n : ℕ) (e : Fin (n+3) ↪ V)
    (hE : ∀ i, G.Adj (e i) (e (finRotate (n+3) i)))
    (hmarked : ∀ v, M v = true → ∀ {x y}, G.Adj v x → G.Adj v y →
      port v x = port v y → x = y)
    (hunmarked : ∀ v, M v = false → ∀ {w}, G.Adj v w → port v w = 0)
    (k : ℕ) (hk : k ≤ (List.finRange (n+3)).countP (fun i => M (e i))) :
    ∃ W : List (V × Fin 3), CycleWord (truncatedGraph G M port).Adj W ∧
      W.length = n+3 + (List.finRange (n+3)).countP (fun i => M (e i)) + k :=
  indexed_lift_interval G.Adj M port n e (fun {_ _} ha => ha.symm) hE hmarked hunmarked k hk

#print axioms graph_lift_interval
end TriangleLift

