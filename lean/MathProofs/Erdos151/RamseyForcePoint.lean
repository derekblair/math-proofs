import MathProofs.Erdos151.RamseyForceRows

/-! Each point counted in an enlarged row belongs to the original
row. Otherwise the corresponding independent test set could be
extended by one vertex beyond the independence bound. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.ActiveCuts.RowMasks.CutSearch

variable {V : Type*} {G : SimpleGraph V} {S : Finset V} {v w : V}
    {g : List ℕ} {f : ℕ → V} {k : ℕ}

private theorem singleton_hit {a b i : ℕ} {T J : Finset V}
    (r : Layout G (dual G S v) g f) (sub : T ⊆ dual G S v)
    (u : Codes f g.length a T) (c : Codes f g.length b J)
    (eq : a &&& b = 2^i) {x : V} (m : x ∈ T) (n : x ∈ J) : x = f i := by
  obtain ⟨j,t,rfl⟩ := r.onto x (sub m)
  have p : (a &&& b).testBit j = true := by
    rw [Nat.testBit_and,Bool.and_eq_true]
    exact ⟨(u j t).mpr m,(c j t).mpr n⟩
  rw [eq,Nat.testBit_two_pow,decide_eq_true_eq] at p
  exact congrArg f p.symm

variable {B : V → ℕ} {ws : List V}

theorem forced_point (h : Thin G S (k+1)) (m : v ∈ S)
    (r : Layout G (dual G S v) g f) (enc : CoversRows G S v g f B)
    (nd : ws.Nodup) (allW : ws.toFinset = neighborsIn G S v)
    (j : w ∈ neighborsIn G S v) {i : ℕ}
    (hit : i ∈ forcedBits g.length (tightTests g k (ws.map B)) (B w)) :
    f i ∈ neighborsIn G (dual G S v) w := by
  obtain ⟨z,u,e⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp (List.mem_filter.mp hit).2).2
  have eq : z.1 &&& B w = 2^i := by simpa using e
  obtain ⟨l,t⟩ := List.mem_filter.mp u
  obtain ⟨T,sub,ind,sz,c⟩ := r.all_sound l
  let ys := ws.filter fun x => z.1 &&& B x == 0
  have tight : z.2 + ys.length = k+1 := by
    simpa only [List.filter_map,List.length_map,beq_iff_eq,ys,Function.comp_def] using t
  have info (x) (a : x ∈ ys.toFinset) : x ∈ neighborsIn G S v ∧ z.1 &&& B x = 0 := by
    obtain ⟨b,d⟩ := List.mem_filter.mp (List.mem_toFinset.mp a)
    exact ⟨by rw [← allW]; exact List.mem_toFinset.mpr b,by simpa using d⟩
  have fresh : w ∉ ys.toFinset := by
    intro a
    have := (info w a).2
    rw [eq] at this
    exact (Nat.pow_pos (n := i) (by decide : 0 < (2:ℕ))).ne' this
  by_contra no
  have upper := missed h m sub ind (W := insert w ys.toFinset)
    (insert_subset j (fun _ a => (info _ a).1)) (by
      intro x a
      rcases mem_insert.mp a with rfl|b
      · obtain ⟨J,s,d⟩ := enc _ j
        apply disjoint_left.mpr
        intro y p q
        exact no ((singleton_hit r sub c d eq p (s q)) ▸ q)
      obtain ⟨_,s,d⟩ := enc x (info x b).1
      exact Disjoint.mono_right s (r.disjoint sub c d (info x b).2))
  rw [sz,card_insert_of_notMem fresh,List.toFinset_card_of_nodup
    (show ys.Nodup from nd.filter _)] at upper
  omega

theorem forced_length (h : Thin G S (k+1)) (m : v ∈ S)
    (r : Layout G (dual G S v) g f) (enc : CoversRows G S v g f B)
    (nd : ws.Nodup) (allW : ws.toFinset = neighborsIn G S v)
    (j : w ∈ neighborsIn G S v) :
    (forcedBits g.length (tightTests g k (ws.map B)) (B w)).length + 1 ≤
      (neighborsIn G S w).card := by
  let idxs := forcedBits g.length (tightTests g k (ws.map B)) (B w)
  have in_range (i) (a : i ∈ idxs.toFinset) : i < g.length :=
    List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp a)).1
  have inj : Set.InjOn f (idxs.toFinset : Set ℕ) :=
    fun i a l b => r.inj i (in_range i a) l (in_range l b)
  have sub : idxs.toFinset.image f ⊆ neighborsIn G (dual G S v) w := by
    intro x u
    obtain ⟨i,a,rfl⟩ := mem_image.mp u
    exact forced_point h m r enc nd allW j (List.mem_toFinset.mp a)
  have small := card_le_card sub
  rw [card_image_of_injOn inj,List.toFinset_card_of_nodup
    (show idxs.Nodup from List.nodup_range.filter _)] at small
  rw [← h.row_size m j]
  exact Nat.add_le_add_right small 1

end Erdos151.ActiveCuts.RowMasks.CutSearch
