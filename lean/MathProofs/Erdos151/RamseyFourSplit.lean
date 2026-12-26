import MathProofs.Erdos151.RamseyCliqueLinks

/-! Split a four-clique into pairs. Each vertex chooses one live
outsider missed by the opposite pair and adjacent to every other
live outsider at that vertex. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.FourSplit

variable {V : Type*} {G : SimpleGraph V} {Q : Finset V} {x y u v : V}

def opposite (Q : Finset V) (color : V → Bool) (x : V) :=
  Q.filter fun y => color y ≠ color x

theorem balanced (size : Q.card = 4) :
    ∃ color : V → Bool, ∀ x, (opposite Q color x).card = 2 := by
  obtain ⟨B,sub,n⟩ := exists_subset_card_eq (show 2 ≤ Q.card by omega)
  let color := fun x => decide (x ∈ B)
  refine ⟨color,fun x => ?_⟩
  by_cases m : x ∈ B
  · have eq : opposite Q color x = Q \ B := by
      ext y
      simp [opposite,color,m]
    rw [eq,card_sdiff_of_subset sub,size,n]
  have eq : opposite Q color x = B := by
    ext y
    simp [opposite,color,m,show y ∈ Q ∧ y ∈ B ↔ y ∈ B from
      ⟨And.right,fun i => ⟨sub i,i⟩⟩]
  rwa [eq]

variable [Fintype V]

structure Closed (G : SimpleGraph V) (Q : Finset V) : Prop where
  four : G.IsNClique 4 Q
  bad : ¬ Determined G Q
  low : ∀ x ∈ Q, (liveLink G univ x).card ≤ 6
  fail : ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → ¬ MissedIndependent G x y

theorem Closed.pair (h : Closed G Q) (i : x ∈ Q) (j : y ∈ Q) (ne : x ≠ y) :
    ∃ w ∈ outsiders G Q x, G.Adj y w ∧
      (∀ z ∈ outsiders G Q x, G.Adj y z → z = w) ∧ (outsiders G Q x).card = 3 ∧
      G.IsClique (↑((outsiders G Q x).erase w) : Set V) :=
  outside_pair h.four h.bad i j ne (h.low x i) (h.fail x i y j ne)

/-- An outsider on a pair must miss some other member of Q.
Otherwise the pair determines Q by uniqueness. -/
theorem Closed.missing (h : Closed G Q) (i : x ∈ Q) (j : y ∈ Q) (ne : x ≠ y)
    (m : u ∈ outsiders G Q x) (e : G.Adj y u) : ∃ r ∈ Q, ¬ G.Adj r u := by
  obtain ⟨w,_,_,unique,_,_⟩ := h.pair i j ne
  by_contra! all
  apply h.bad
  refine ⟨x,i,y,j,ne,?_⟩
  intro z k a xa ya za
  by_cases aq : a ∈ Q
  · exact h.four.1 k aq za
  have eq := (unique a (outside_of_triangle xa (h.four.1 i j ne) ya aq) ya).trans
    (unique u m e).symm
  rw [eq]
  exact all z k

/-- When two distinct outsiders are used by partners, the third
sees both, by the two missed edges. -/
theorem third (m : u ∈ outsiders G Q x) (n : v ∈ outsiders G Q x) (ne : u ≠ v)
    (size : (outsiders G Q x).card = 3)
    (a : G.IsClique (↑((outsiders G Q x).erase u) : Set V))
    (b : G.IsClique (↑((outsiders G Q x).erase v) : Set V)) :
    ∃ z ∈ outsiders G Q x, z ≠ u ∧ z ≠ v ∧
      ∀ w ∈ outsiders G Q x, z ≠ w → G.Adj z w := by
  let D := outsiders G Q x
  have sub : ({u,v} : Finset V) ⊆ D := insert_subset m (singleton_subset_iff.mpr n)
  have pos : 0 < (D \ {u,v}).card := by
    rw [card_sdiff_of_subset sub,card_pair_eq_two_iff.mpr ne]
    change 0 < (outsiders G Q x).card - 2
    omega
  obtain ⟨z,t⟩ := card_pos.mp pos
  obtain ⟨k,out⟩ := mem_sdiff.mp t
  have zu : z ≠ u := fun eq => out (mem_insert.mpr (.inl eq))
  have zv : z ≠ v := fun eq => out (mem_insert.mpr (.inr (mem_singleton.mpr eq)))
  refine ⟨z,k,zu,zv,?_⟩
  intro w l zw
  by_cases wu : w = u
  · exact b (mem_erase.mpr ⟨zv,k⟩) (mem_erase.mpr ⟨fun e => ne (wu.symm.trans e),l⟩) zw
  exact a (mem_erase.mpr ⟨zu,k⟩) (mem_erase.mpr ⟨wu,l⟩) zw

variable {color : V → Bool}

structure Choice (G : SimpleGraph V) (Q : Finset V) (color : V → Bool) (x z : V) : Prop where
  live : z ∈ outsiders G Q x
  miss : ∀ y ∈ opposite Q color x, ¬ G.Adj y z
  sees : ∀ w ∈ outsiders G Q x, z ≠ w → G.Adj z w

theorem Closed.choose (h : Closed G Q) (bal : ∀ x, (opposite Q color x).card = 2)
    (x : V) (i : x ∈ Q) : ∃ z, Choice G Q color x z := by
  obtain ⟨c,d,cd,eq⟩ := card_eq_two.mp (bal x)
  have cm : c ∈ opposite Q color x := by rw [eq]; simp
  have dm : d ∈ opposite Q color x := by rw [eq]; simp
  obtain ⟨j,cx⟩ := mem_filter.mp cm
  obtain ⟨k,dx⟩ := mem_filter.mp dm
  have xc : x ≠ c := fun e => cx (congrArg color e.symm)
  have xd : x ≠ d := fun e => dx (congrArg color e.symm)
  obtain ⟨u,m,cu,onlyC,size,a⟩ := h.pair i j xc
  obtain ⟨v,n,dv,onlyD,_,b⟩ := h.pair i k xd
  have pick : ∃ z ∈ outsiders G Q x, z ≠ u ∧ z ≠ v ∧
      ∀ w ∈ outsiders G Q x, z ≠ w → G.Adj z w := by
    by_cases uv : u = v
    · obtain ⟨r,l,no⟩ := h.missing i j xc m cu
      have xr : x ≠ r := fun e => no (e ▸ (mem_outsiders.mp m).1)
      obtain ⟨w,t,rw,_,_,f⟩ := h.pair i l xr
      have uw : u ≠ w := fun e => no (e.symm ▸ rw)
      obtain ⟨z,p,zu,_,sees⟩ := third m t uw size a f
      exact ⟨z,p,zu,fun e => zu (e.trans uv.symm),sees⟩
    exact third m n uv size a b
  obtain ⟨z,p,zu,zv,sees⟩ := pick
  refine ⟨z,p,?_,sees⟩
  intro y t e
  rw [eq,mem_insert,mem_singleton] at t
  exact t.elim (fun yc => zu (onlyC z p (yc ▸ e))) (fun yd => zv (onlyD z p (yd ▸ e)))

end Erdos151.FourSplit
