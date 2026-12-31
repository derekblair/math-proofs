import MathProofs.HasseJump.BagPatchPath

/-! # Packing contacts on the two shores

A maximal set of distant contacts covers every contact. The two sets of
centres can be chosen independently. A route to a centre stays inside
the full component, even when the ambient graph has shorter paths.
-/

namespace HasseJump.Frontier.Detour.Patch
open Finset

variable {n : ℕ} {G : Fin n → Fin n → Bool} {A B U S C D : Area n}
  {a b x : Fin n} {r d : ℕ}

def rim (G : Fin n → Fin n → Bool) (A S : Area n) :=
  A.filter fun u => ∃ x ∈ S, G u x = true

def Far (G : Fin n → Fin n → Bool) (A C : Area n) (d : ℕ) :=
  ∀ u ∈ C, ∀ v ∈ C, u ≠ v → ¬ Short G A u v d

def Packed (G : Fin n → Fin n → Bool) (A S : Area n) (r d : ℕ) :=
  ∀ C ⊆ rim G A S, Far G A C d → C.card ≤ r

structure Net (G : Fin n → Fin n → Bool) (A S C : Area n) (d : ℕ) : Prop where
  inside : C ⊆ A
  reach : ∀ x ∈ S, ∃ a ∈ C, ∃ u, Short G A a u d ∧ G u x = true

theorem Packed.cover (bound : Packed G A S r d) (sym : ∀ u v, G u v = G v u)
    (full : ∀ x ∈ S, ∃ u ∈ A, G u x = true) :
    ∃ C, C.card ≤ r ∧ Net G A S C d := by
  classical
  let pool := (rim G A S).powerset.filter fun W => Far G A W d
  have empty : Far G A (∅ : Area n) d := by
    intro u mu
    simp at mu
  have base : (∅ : Area n) ∈ pool :=
    mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),empty⟩
  obtain ⟨W,mem,top⟩ := exists_max_image pool Finset.card ⟨∅,base⟩
  obtain ⟨sub,apart⟩ := mem_filter.mp mem
  have inc := mem_powerset.mp sub
  refine ⟨W,bound W inc apart,fun _ h => (mem_filter.mp (inc h)).1,?_⟩
  intro x hx
  obtain ⟨u,mu,e⟩ := full x hx
  suffices ∃ a ∈ W, Short G A a u d by
    obtain ⟨a,h,p⟩ := this
    exact ⟨a,h,u,p,e⟩
  by_contra! miss
  have out : u ∉ W := fun h => miss u h (.stay mu)
  have hit : u ∈ rim G A S := mem_filter.mpr ⟨mu,x,hx,e⟩
  have good : Far G A (insert u W) d := by
    intro v mv w mw ne p
    rcases mem_insert.mp mv with rfl | iv <;> rcases mem_insert.mp mw with rfl | iw
    · exact ne rfl
    · exact miss _ iw (p.flip sym)
    · exact miss _ iv p
    · exact apart _ iv _ iw ne p
  have le := top (insert u W) (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hit inc),good⟩)
  rw [card_insert_of_notMem out] at le
  omega

private theorem last_edge {l : List (Fin n)} (p : Route G x a l)
    (ma : a ∈ U) (inside : ∀ v ∈ l, v ∈ U) :
    ∃ u ∈ U, (u = a ∨ Link G U a u) ∧ G u x = true := by
  induction p with
  | edge e => exact ⟨_,ma,.inl rfl,e⟩
  | @step v y ys e _ ih =>
    obtain ⟨my,rest⟩ := List.forall_mem_cons.mp inside
    obtain ⟨u,mu,seen,f⟩ := ih my rest
    refine ⟨u,mu,.inr ?_,f⟩
    rcases seen with rfl | link
    · exact .edge e
    exact link.prepend e my

theorem last_contact (ma : a ∈ U \ S) (sub : S ⊆ U)
    (full : ∀ x ∈ S, Link G (U \ S) a x) :
    ∀ x ∈ S, ∃ u ∈ sideOf G U S a, induced G U u x = true := by
  intro x hx
  obtain ⟨l,p,inside⟩ := full x hx
  obtain ⟨u,mu,seen,e⟩ := last_edge p ma inside
  exact ⟨u,mem_sideOf.mpr ⟨mu,seen⟩,induced_iff.mpr ⟨(mem_sdiff.mp mu).1,sub hx,e⟩⟩

theorem Net.restores (left : Net G A S C d) (right : Net G B S D d)
    (sym : ∀ u v, G u v = G v u) (offA : Disjoint A S) (offB : Disjoint B S) :
    Witnesses (family G (pairs C D)) (2*d+1) S := by
  intro x hx
  obtain ⟨a,ma,u,p,e⟩ := left.reach x hx
  obtain ⟨b,mb,v,q,f⟩ := right.reach x hx
  obtain ⟨l,rl,sl,ml⟩ := p.to_contact e
  obtain ⟨t,rt,st,mt⟩ := (q.flip sym).from_contact ((sym x v).trans f)
  obtain ⟨P,ok,size,sub⟩ := (rl.via rt).trim
  refine ⟨P,⟨a,b,mem_pairs.mpr ⟨ma,mb⟩,ok⟩,size.trans ?_,?_⟩
  · rw [List.length_append,List.length_cons]; omega
  intro y my mem
  obtain ⟨ne,inS⟩ := mem_erase.mp mem
  rcases List.mem_append.mp (List.mem_toFinset.mp (sub my)) with m | m
  · exact disjoint_left.mp offA (ml y m) inS
  rcases List.mem_cons.mp m with eq | hit
  · exact ne eq
  exact disjoint_left.mp offB (mt y hit) inS

end HasseJump.Frontier.Detour.Patch
