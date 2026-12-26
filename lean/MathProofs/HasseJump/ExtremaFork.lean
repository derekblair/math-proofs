import MathProofs.HasseJump.ExtremaSides

/-! # Multiplication on a disjoint union, with all visible ties -/
namespace HasseJump.Extrema
open Finset Sheets SignedBags
open scoped Classical
noncomputable section

variable {V K : Type} [DecidableEq K]

def fork (X Y : Finset (Pin K)) (P Q : Measure K) : Measure K :=
  fun k => P fun s i => Q fun t j =>
    weave X Y s.1 t.1 fun z => k (fuse X Y s t z) (i+j)

variable [DecidableEq V] [Fintype V] [Nonempty V]
  {A B : Finset V} {c : V → K} {L R : Arcs V}

/-- Before moving the signed sums outside the child entries. -/
def pair (A B : Finset V) (c : V → K) (L R : Arcs V) (k : Test K)
    (g m : V → ℕ) (z : Pin K → ℕ) :=
  entry A c L g fun s i => entry B c R m fun t j =>
    k (fuse (pins A c) (pins B c) s t z) (i+j)

omit [DecidableEq V] in
theorem pair_move (A B : Finset V) (c : V → K) (L R : Arcs V) (k : Test K)
    (g m : V → ℕ) :
    weave (pins A c) (pins B c) (view A c (tied L g) g).1 (view B c (tied R m) m).1
      (pair A B c L R k g m) =
    entry A c L g fun s i => entry B c R m fun t j =>
      weave (pins A c) (pins B c) s.1 t.1 fun z =>
        k (fuse (pins A c) (pins B c) s t z) (i+j) := by
  by_cases l : Good L g
  · by_cases r : Good R m
    · simp only [pair,entry,l,r,ite_true,weave,integral,mul_sum]
      apply sum_congr rfl
      intro z _
      split <;> ring
    · simp [pair,entry,l,r,weave,integral]
  · simp [pair,entry,l,weave,integral]

theorem fork_total (h : Separate A B c) (l : endsOf L ⊆ A) (r : endsOf R ⊆ B) :
    total (A ∪ B) c (unionR L R) =
      fork (pins A c) (pins B c) (total A c L) (total B c R) := by
  funext k
  let u := fun g => (view A c (tied L g) g).1
  let v := fun m => (view B c (tied R m) m).1
  let F := fun f => entry (A ∪ B) c (unionR L R) f k
  let G := pair A B c L R k
  have decomp : integral (A ∪ B) F =
      integral A fun g => integral B fun m => weave (pins A c) (pins B c) (u g) (v m) (G g m) := by
    apply weave_integral h.vertices
    intro g m
    let p := fun i => if i ∈ pins A c then witness A c g i else witness B c m i
    have pl (i) (hi : i ∈ pins A c) : p i = witness A c g i := ite_eq_left hi
    have pr (i) (hi : i ∈ pins B c) : p i = witness B c m i :=
      ite_eq_right (fun e => disjoint_left.mp h.colors e hi)
    refine ⟨p,?_,?_,?_,?_,?_⟩
    · intro x hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      rw [pl i hi]
      exact witness_mem hi g
    · intro x hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      rw [pr i hi]
      exact witness_mem hi m
    · intro i hi j hj
      simp only [Function.comp_apply,pl i hi,pl j hj]
      exact view_order A c (tied L g) g i hi j hj
    · intro i hi j hj
      simp only [Function.comp_apply,pr i hi,pr j hj]
      exact view_order B c (tied R m) m i hi j hj
    · intro f z a b w
      have apart := apart_nil h.vertices l r
      have num := (score_add (fun _ => 1) (tied_disjoint apart f)).2
      have left : Good L f ↔ Good L g := by rw [good_iff,good_iff,legal_local l a]
      have right : Good R f ↔ Good R m := by rw [good_iff,good_iff,legal_local r b]
      have sz : cardRel (tied (unionR L R) f) =
          cardRel (tied L g) + cardRel (tied R m) := by
        rw [tied_union,num,tied_local l a,tied_local r b]
      simp only [F,G,pair,entry,good_union apart,left,right,sz,polarity_add,
        fuse_view h l r a b pl pr w]
      by_cases t : Good L g
      · by_cases e : Good R m <;> simp [t,e,mul_assoc]
      · simp [t]
  change integral (A ∪ B) F = _
  rw [decomp]
  unfold fork total
  apply congrArg (integral A)
  funext g
  unfold u v G
  simp_rw [pair_move]
  by_cases ok : Good L g
  · simp only [entry,ok,ite_true,integral,mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  · simp [entry,ok,integral]

end
end HasseJump.Extrema
