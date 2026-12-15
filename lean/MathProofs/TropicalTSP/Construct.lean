import MathProofs.TropicalTSP.Split

/-! Attainability uses genuine binary trees. The sum over the cuts is
implemented by one copy of each pair of trees and binary minimum gates. -/
noncomputable section
namespace TSP
open Finset
open scoped Classical
variable {V : Type}

def Realizes (r : Prices) (P : Family V) (z : ℝ) :=
  ∃ f : Tree V, f.Pure ∧ f.Solves P ∧ f.cost r + r.c = z

variable {r : Prices} {P Q : Family V} {z w : ℝ}

lemma Realizes.add (hp : Realizes r P z) (hq : Realizes r Q w) :
    Realizes r (join P Q) (z+w+r.b-r.c) := by
  obtain ⟨f,hf,sf,rfl⟩ := hp
  obtain ⟨g,hg,sg,rfl⟩ := hq
  refine ⟨f.plus g,⟨hf,hg⟩,?_,by rw [Tree.cost]; ring⟩
  intro u
  obtain ⟨⟨x,hx,ex⟩,a⟩ := sf u
  obtain ⟨⟨y,hy,ey⟩,b⟩ := sg u
  rw [Tree.eval]
  refine ⟨⟨x+y,mem_join.mpr ⟨x,hx,y,hy,rfl⟩,by rw [value_add,ex,ey]⟩,?_⟩
  intro m hm
  obtain ⟨i,hi,j,hj,rfl⟩ := mem_join.mp hm
  rw [value_add]
  exact add_le_add (a i hi) (b j hj)

lemma Realizes.union (hp : Realizes r P z) (hq : Realizes r Q w) :
    Realizes r (P ∪ Q) (z+w) := by
  obtain ⟨f,hf,sf,rfl⟩ := hp
  obtain ⟨g,hg,sg,rfl⟩ := hq
  refine ⟨f.best g,⟨hf,hg⟩,?_,by rw [Tree.cost]; ring⟩
  intro u
  obtain ⟨⟨x,hx,ex⟩,a⟩ := sf u
  obtain ⟨⟨y,hy,ey⟩,b⟩ := sg u
  rw [Tree.eval]
  constructor
  · rcases le_total (f.eval u) (g.eval u) with h|h
    · exact ⟨x,mem_union_left _ hx,ex.trans (min_eq_left h).symm⟩
    · exact ⟨y,mem_union_right _ hy,ey.trans (min_eq_right h).symm⟩
  · intro m hm
    exact (mem_union.mp hm).elim (fun h => (min_le_left ..).trans (a _ h))
      (fun h => (min_le_right ..).trans (b _ h))

lemma alternatives {I : Type} {T : Finset I} (h : T.Nonempty) (f : I → Family V)
    (hT : ∀ i ∈ T, Realizes r (f i) z) :
    Realizes r (T.biUnion f) (T.card * z) := by
  induction T using Finset.induction_on with
  | empty => simp at h
  | @insert i T hi ih =>
    have a := hT i (mem_insert_self ..)
    by_cases ht : T.Nonempty
    · have b := ih ht (fun j hj => hT j (mem_insert_of_mem hj))
      rw [biUnion_insert,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul,
        add_comm]
      exact a.union b
    · rw [not_nonempty_iff_eq_empty.mp ht]
      simpa using a

theorem construct (r : Prices) {s t : V} {S : Finset V}
    (hs : s ∉ S) (ht : t ∉ S) (valid : S = ∅ → s ≠ t) :
    Realizes r (routes s t S) (K r (S.card+1)) := by
  generalize he : S.card+1 = d
  induction d using Nat.strong_induction_on generalizing s t S with
  | h d ih =>
    subst d
    by_cases h : S = ∅
    · subst S
      refine ⟨.var (s,t) (valid rfl),trivial,?_,by simp [Tree.cost]⟩
      intro u
      have he : routes s t ∅ = {{(s,t)}} := by simp [routes,orders,walk]
      simp [he,Optimal,Tree.eval,value]
    obtain ⟨p,hp,hd,e⟩ := split_eq r (show 1 < S.card+1 from
      Nat.succ_lt_succ (card_pos.mpr (nonempty_iff_ne_empty.mpr h)))
    have hc : (cuts S p).Nonempty := card_pos.mp (by rw [cuts_card S hp]; exact J_pos hp hd)
    rw [decomposition s t hp (by omega : p ≤ S.card),e,← cuts_card S hp]
    apply alternatives hc
    intro z hz
    obtain ⟨hx,sub,size⟩ := cut_iff.mp hz
    have h1 : z.2.card+1 = p := by omega
    have h2 : (rest S z).card+1 = S.card+1-p := by rw [rest_card hz hp]; omega
    apply Realizes.add
    · rw [← h1]
      apply ih _ (by omega) _ _ _ rfl
      · exact fun hh => hs (mem_erase.mp (sub hh)).2
      · exact fun hh => (mem_erase.mp (sub hh)).1 rfl
      · exact fun _ he => hs (he.symm ▸ hx)
    · rw [← h2]
      apply ih _ (by omega) _ _ _ rfl
      · simp [rest]
      · exact fun hh => ht (mem_erase.mp (mem_sdiff.mp hh).1).2
      · exact fun _ he => ht (he ▸ hx)

end TSP
