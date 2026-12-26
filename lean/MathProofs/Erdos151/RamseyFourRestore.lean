import MathProofs.Erdos151.RamseyFourSplit

/-! Keep the four edges across a balanced split, one selected spoke at
each vertex and the original lone edges. A clique avoiding these edges
would force the two opposite vertices to determine the four-clique. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.FourSplit

variable {V : Type*} {G : SimpleGraph V} {Q C : Finset V} {color : V → Bool} {f : V → V}
  {x y z c d w : V}

def keep (G : SimpleGraph V) (Q : Finset V) (color : V → Bool) (f : V → V) (x y : V) : Prop :=
  Lone G x y ∨ (x ∈ Q ∧ y ∈ Q ∧ color x ≠ color y) ∨
    (x ∈ Q ∧ y = f x) ∨ (y ∈ Q ∧ x = f y)

theorem keep_swap (e : keep G Q color f x y) : keep G Q color f y x := by
  rcases e with a|⟨i,j,ne⟩|b
  · exact Or.inl (lone_symm G a)
  · exact Or.inr (Or.inl ⟨j,i,ne.symm⟩)
  exact Or.inr (Or.inr b.symm)

private theorem two_colors (a b c : Bool) (p : a ≠ b) (q : a ≠ c) : b = c := by
  cases a <;> cases b <;> cases c <;> simp_all

variable [Fintype V]

theorem keep_safe (pick : ∀ a ∈ Q, Choice G Q color a (f a))
    (i : x ∈ Q) (xy : G.Adj x y) (xz : G.Adj x z) (yz : G.Adj y z)
    (p : keep G Q color f x y) (q : keep G Q color f x z)
    (r : keep G Q color f y z ∨ (y ∉ Q ∧ z ∉ Q)) : False := by
  have classify {a b} (j : a ∈ Q) (k : keep G Q color f a b) (live : ¬ Lone G a b) :
      (b ∈ Q ∧ color a ≠ color b) ∨ b = f a := by
    rcases k with t|⟨_,m,ne⟩|⟨_,eq⟩|⟨m,eq⟩
    · exact (live t).elim
    · exact Or.inl ⟨m,ne⟩
    · exact Or.inr eq
    exact ((mem_outsiders.mp (pick b m).live).2.2 (eq ▸ j)).elim
  rcases classify i p (fun l => l.2 ⟨z,xz,yz⟩) with ⟨j,a⟩|u <;>
    rcases classify i q (fun l => l.2 ⟨y,xy,yz.symm⟩) with ⟨k,b⟩|v
  · have e := r.resolve_right fun t => t.1 j
    rcases classify j e (fun l => l.2 ⟨x,xy.symm,xz.symm⟩) with ⟨_,ne⟩|eq
    · exact ne (two_colors _ _ _ a b)
    exact (mem_outsiders.mp (pick y j).live).2.2 (eq ▸ k)
  · exact (pick x i).miss y (mem_filter.mpr ⟨j,a.symm⟩) (v ▸ yz)
  · exact (pick x i).miss z (mem_filter.mpr ⟨k,b.symm⟩) (u ▸ yz.symm)
  exact yz.ne (u.trans v.symm)

/-- If both opposite vertices miss a live outsider other than the
chosen one, their contacts in this link have to coincide. -/
theorem Closed.shared (h : Closed G Q) (i : x ∈ Q) (p : Choice G Q color x z)
    (j : c ∈ opposite Q color x) (k : d ∈ opposite Q color x)
    (m : w ∈ outsiders G Q x) (ne : w ≠ z) (a : ¬ G.Adj c w) (b : ¬ G.Adj d w) :
    ∃ v ∈ outsiders G Q x, G.Adj c v ∧ G.Adj d v := by
  have get {y} (t : y ∈ opposite Q color x) (no : ¬ G.Adj y w) :
      ∃ v ∈ outsiders G Q x \ {w,z}, G.Adj y v := by
    obtain ⟨r,diff⟩ := mem_filter.mp t
    obtain ⟨v,l,e,_⟩ := (h.center i).pair r (fun eq => diff (congrArg color eq.symm))
    refine ⟨v,mem_sdiff.mpr ⟨l,?_⟩,e⟩
    rw [mem_insert,mem_singleton]
    exact fun s => s.elim (fun eq => no (eq ▸ e)) (fun eq => p.miss y t (eq ▸ e))
  obtain ⟨u,r,cu⟩ := get j a
  obtain ⟨v,t,dv⟩ := get k b
  have sub : ({w,z} : Finset V) ⊆ outsiders G Q x := insert_subset m (singleton_subset_iff.mpr p.live)
  have small : (outsiders G Q x \ {w,z}).card ≤ 1 := by
    rw [card_sdiff_of_subset sub,card_pair_eq_two_iff.mpr ne]
    have := outside_bound h.four i
    have := h.low x i
    omega
  have eq : v = u := card_le_one_iff.mp small t r
  exact ⟨u,(mem_sdiff.mp r).1,cu,eq ▸ dv⟩

/-- A missed maximal clique through x must contain another member
of Q. Otherwise the chosen outsider could be added to it. -/
theorem second (pick : ∀ a ∈ Q, Choice G Q color a (f a))
    (clique : G.IsClique (C : Set V)) (maximal : ∀ z, (∀ w ∈ C, G.Adj z w) → z ∈ C)
    (miss : ∀ a ∈ C, a ∈ Q → ∀ b ∈ C, G.Adj a b → ¬ keep G Q color f a b)
    (m : x ∈ C) (i : x ∈ Q) : ∃ y ∈ C, y ∈ Q ∧ x ≠ y := by
  have edge := (mem_outsiders.mp (pick x i).live).1
  have out : f x ∉ C := fun t => miss x m i _ t edge (Or.inr (Or.inr (Or.inl ⟨i,rfl⟩)))
  by_contra none
  apply out
  apply maximal
  intro w k
  by_cases eq : x = w
  · rw [← eq]
    exact edge.symm
  have xw := clique m k eq
  have live : w ∈ outsiders G Q x := mem_outsiders.mpr
    ⟨xw,fun l => miss x m i w k xw (Or.inl l),fun j => none ⟨w,k,j,eq⟩⟩
  exact (pick x i).sees w live (fun e => out (e.symm ▸ k))

set_option maxHeartbeats 800000 in
theorem Closed.block (h : Closed G Q) (bal : ∀ x, (opposite Q color x).card = 2)
    (pick : ∀ a ∈ Q, Choice G Q color a (f a)) :
    BlockChoice G Q (keep G Q color f) := by
  refine ⟨fun _ _ => keep_swap,fun _ _ _ => keep_safe pick,?_⟩
  intro C _ clique maximal x m i
  by_contra none
  have miss (a) (l : a ∈ C) (k : a ∈ Q) (b) (t : b ∈ C) (e : G.Adj a b) :
      ¬ keep G Q color f a b := fun r => none ⟨a,l,k,b,t,e,r⟩
  obtain ⟨y,n,j,xy⟩ := second pick clique maximal miss m i
  have away {a} (t : a ∈ opposite Q color x) : a ∉ C := by
    obtain ⟨k,diff⟩ := mem_filter.mp t
    have ne : x ≠ a := fun eq => diff (congrArg color eq.symm)
    exact fun l => miss x m i a l (clique m l ne) (Or.inr (Or.inl ⟨i,k,diff.symm⟩))
  have sub : ({x,y} : Finset V) ⊆ Q \ opposite Q color x :=
    insert_subset (mem_sdiff.mpr ⟨i,fun t => away t m⟩)
      (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨j,fun t => away t n⟩))
  have eq := eq_of_subset_of_card_le sub (by
    rw [card_sdiff_of_subset (show opposite Q color x ⊆ Q from filter_subset _ _),
      h.four.2,bal x,card_pair_eq_two_iff.mpr xy] <;> decide)
  obtain ⟨c,d,cd,opp⟩ := card_eq_two.mp (bal x)
  have cm : c ∈ opposite Q color x := by rw [opp]; simp
  have dm : d ∈ opposite Q color x := by rw [opp]; simp
  have cq : c ∈ Q := (mem_filter.mp cm).1
  have dq : d ∈ Q := (mem_filter.mp dm).1
  -- Any outsider in C is the unique common outside neighbor of x and y.
  obtain ⟨w,t,_,unique,_⟩ := (h.center i).pair j xy
  have must {a} (u : a ∈ opposite Q color x) : w ∈ C ∧ ¬ G.Adj a w := by
    obtain ⟨v,k,no⟩ : ∃ v ∈ C, ¬ G.Adj a v := by
      by_contra! all
      exact away u (maximal a all)
    have vq : v ∉ Q := fun l => no (h.four.1 (mem_filter.mp u).1 l
      (fun av => away u (av.symm ▸ k)))
    have xv := clique m k (fun e => vq (e ▸ i))
    have yv := clique n k (fun e => vq (e ▸ j))
    have vw := unique v (outside_of_triangle xv (clique m n xy) yv vq) yv
    exact ⟨vw ▸ k,vw ▸ no⟩
  obtain ⟨wc,cw⟩ := must cm
  have dw := (must dm).2
  -- The attachment of c,d misses one member r of the near pair.
  obtain ⟨u,l,du,uniqueU,_⟩ := (h.center cq).pair dq cd
  obtain ⟨r,rq,ru⟩ := (h.center cq).missing dq cd l du
  have near : r ∉ opposite Q color x := by
    rw [opp,mem_insert,mem_singleton]
    exact fun e => e.elim (fun rc => ru (rc.symm ▸ (mem_outsiders.mp l).1))
      (fun rd => ru (rd.symm ▸ du))
  have rc : r ∈ C := by
    have p : r ∈ Q \ opposite Q color x := mem_sdiff.mpr ⟨rq,near⟩
    rw [← eq] at p
    exact (show ({x,y} : Finset V) ⊆ C from insert_subset m (singleton_subset_iff.mpr n)) p
  have same : color r = color x := by
    by_contra diff
    exact near (mem_filter.mpr ⟨rq,diff⟩)
  have other : opposite Q color r = opposite Q color x := by unfold opposite; rw [same]
  have rwEdge := clique rc wc (fun e => (mem_outsiders.mp t).2.2 (e ▸ rq))
  have no := miss r rc rq w wc rwEdge
  have live : w ∈ outsiders G Q r := mem_outsiders.mpr
    ⟨rwEdge,fun a => no (Or.inl a),(mem_outsiders.mp t).2.2⟩
  have diff : w ≠ f r := fun e => no (Or.inr (Or.inr (Or.inl ⟨rq,e⟩)))
  obtain ⟨v,p,cv,dv⟩ := h.shared (c := c) (d := d) rq (pick r rq) (other.symm ▸ cm) (other.symm ▸ dm)
    live diff cw dw
  have vu := uniqueU v (outside_of_triangle cv (h.four.1 cq dq cd) dv
    (mem_outsiders.mp p).2.2) dv
  exact ru (vu ▸ (mem_outsiders.mp p).1)

theorem Closed.restore (h : Closed G Q) (off : HasReduction (inside G (univ \ Q))) :
    HasReduction G := by
  obtain ⟨color,bal⟩ := balanced h.four.2
  obtain ⟨x,_⟩ := card_pos.mp (show 0 < Q.card by rw [h.four.2]; decide)
  letI : Nonempty V := ⟨x⟩
  choose! f pick using h.choose bal
  exact HasReduction.restore_block (h.block bal pick) off

end Erdos151.FourSplit
