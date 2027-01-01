import MathProofs.HasseJump.ExpressionPullback

/-! # Deleting vertices saves two nodes per omitted name

When the retained support is nonempty, discard an entire missing
branch with its parent fork. Its leaves and binary nodes pay the
same price that cloning will cost in the reverse direction.
-/

namespace HasseJump.Clique.Search.Profiles
open Term Finset

variable {V W K : Type} [DecidableEq V] [DecidableEq W] [DecidableEq K]
  {f : W → V} {d : Bool} {t l r : Term V K} {u : Term W K}

private theorem leftOnly (h : Pull d f l u) (gone : ∀ x, f x ∉ r.verts) :
    Pull d f (.fork l r) u := by
  refine ⟨h.valid,?_,?_,?_⟩
  · intro x
    simp only [verts,mem_union,gone,or_false,h.mem]
  · intro x hx
    rw [Term.color,if_pos ((h.mem x).mp hx),h.color x hx]
  · intro x hx y hy
    simp only [Term.edge,gone,(h.mem x).mp hx,(h.mem y).mp hy,true_and,false_and,
      or_false,h.edge x hx y hy]

private theorem rightOnly (h : Pull d f r u) (gone : ∀ x, f x ∉ l.verts) :
    Pull d f (.fork l r) u := by
  refine ⟨h.valid,?_,?_,?_⟩
  · intro x
    simp only [verts,mem_union,gone,false_or,h.mem]
  · intro x hx
    rw [Term.color,if_neg (gone x),h.color x hx]
  · intro x hx y hy
    simp only [Term.edge,gone,(h.mem x).mp hx,(h.mem y).mp hy,true_and,false_and,
      false_or,h.edge x hx y hy]

theorem trim (d : Bool) (inj : Function.Injective f) (ok : t.Valid)
    (live : ∃ x, f x ∈ t.verts) :
    ∃ u, Pull d f t u ∧ u.nodes + 2*t.verts.card ≤ t.nodes + 2*u.verts.card := by
  induction t with
  | empty i => simp [verts] at live
  | leaf v i =>
    obtain ⟨x,hx⟩ := live
    have e : f x = v := mem_singleton.mp hx
    subst v
    refine ⟨.leaf x i,⟨trivial,?_,fun _ _ => rfl,fun _ _ _ _ => Iff.rfl⟩,?_⟩
    · intro y
      simp only [verts,mem_singleton,inj.eq_iff]
    · simp [verts,nodes]
  | fork l r il ir =>
    rw [fork_card ok,nodes]
    by_cases left : ∃ x, f x ∈ l.verts
    · obtain ⟨a,ha,sa⟩ := il ok.1 left
      by_cases right : ∃ x, f x ∈ r.verts
      · obtain ⟨b,hb,sb⟩ := ir ok.2.1 right
        have p := ha.fork hb ok
        refine ⟨_,p,?_⟩
        rw [fork_card p.valid,nodes]
        omega
      · refine ⟨_,leftOnly (r := r) ha (not_exists.mp right),?_⟩
        have := leaves_le r
        omega
    · obtain ⟨x,hx⟩ := live
      have right := (mem_union.mp hx).resolve_left (not_exists.mp left x)
      obtain ⟨b,hb,sb⟩ := ir ok.2.1 ⟨x,right⟩
      refine ⟨_,rightOnly (l := l) hb (not_exists.mp left),?_⟩
      have := leaves_le l
      omega
  | paint i j t ih =>
    obtain ⟨u,h,s⟩ := ih ok live
    refine ⟨_,h.paint i j,?_⟩
    rw [nodes,nodes,verts,verts]
    omega
  | link i j t ih =>
    obtain ⟨u,h,s⟩ := ih ok.1 live
    refine ⟨_,h.link ok.2,?_⟩
    rw [nodes,nodes,verts,verts]
    omega

omit [DecidableEq K] in
theorem full_card {n : ℕ} {v : Term (Fin n) K} (p : ∀ x, x ∈ v.verts) :
    v.verts.card = n := by
  rw [eq_univ_of_forall p,card_univ,Fintype.card_fin]

omit [DecidableEq V] [DecidableEq K] in
private theorem colour_exists (s : Term V K) : ∃ _i : K, 1 ≤ s.nodes := by
  induction s with
  | empty i => exact ⟨i,le_rfl⟩
  | leaf _ i => exact ⟨i,le_rfl⟩
  | fork l r il _ => exact ⟨il.choose,Nat.succ_pos _⟩
  | paint i j t _ => exact ⟨i,Nat.succ_pos _⟩
  | link i j t _ => exact ⟨i,Nat.succ_pos _⟩

/-- Delete all but one representative of each class. -/
theorem representatives {n m : ℕ} {G : Fin n → Fin n → Prop} {H : Fin m → Fin m → Prop}
    {q : Fin n → Fin m} (onto : Function.Surjective q)
    (eq : ∀ x y, H (q x) (q y) ↔ G x y)
    {s : Term (Fin n) K} (p : s.Presents d G) :
    ∃ v : Term (Fin m) K, v.Presents d H ∧ v.nodes + 2*n ≤ s.nodes + 2*m := by
  by_cases live : Nonempty (Fin n)
  · choose g hg using onto
    have inv : Function.LeftInverse q g := hg
    obtain ⟨x⟩ := live
    obtain ⟨v,h,small⟩ := trim d inv.injective p.1 ⟨q x,p.2.1 _⟩
    have good : v.Presents d H := h.presents p fun a b => by
      rw [← eq,hg,hg]
    rw [full_card p.2.1,full_card good.2.1] at small
    exact ⟨_,good,small⟩
  · have zero : n = 0 := Nat.eq_zero_of_not_pos fun h => live ⟨⟨0,h⟩⟩
    have no (x : Fin m) : False := live ⟨(onto x).choose⟩
    obtain ⟨i,h⟩ := colour_exists s
    refine ⟨.empty i,⟨trivial,fun x => (no x).elim,fun x => (no x).elim⟩,?_⟩
    rw [nodes]
    omega

end HasseJump.Clique.Search.Profiles
