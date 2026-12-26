import MathProofs.Erdos151.RamseySmallCenter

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

theorem Closed.center (h : Closed G Q) (i : x ∈ Q) : SmallCenter G Q x :=
  ⟨h.four,h.bad,i,h.low x i,h.fail x i⟩

variable {color : V → Bool}

structure Choice (G : SimpleGraph V) (Q : Finset V) (color : V → Bool) (x z : V) : Prop where
  live : z ∈ outsiders G Q x
  miss : ∀ y ∈ opposite Q color x, ¬ G.Adj y z
  sees : ∀ w ∈ outsiders G Q x, z ≠ w → G.Adj z w

theorem Closed.choose (h : Closed G Q) (bal : ∀ x, (opposite Q color x).card = 2)
    (x : V) (i : x ∈ Q) : ∃ z, Choice G Q color x z := by
  obtain ⟨c,d,_,eq⟩ := card_eq_two.mp (bal x)
  have cm : c ∈ opposite Q color x := by rw [eq]; simp
  have dm : d ∈ opposite Q color x := by rw [eq]; simp
  obtain ⟨j,cx⟩ := mem_filter.mp cm
  obtain ⟨k,dx⟩ := mem_filter.mp dm
  have xc : x ≠ c := fun e => cx (congrArg color e.symm)
  have xd : x ≠ d := fun e => dx (congrArg color e.symm)
  obtain ⟨u,m,cu,onlyC,size,a⟩ := (h.center i).pair j xc
  obtain ⟨v,n,dv,onlyD,_,b⟩ := (h.center i).pair k xd
  have pick : ∃ z ∈ outsiders G Q x, z ≠ u ∧ z ≠ v ∧
      ∀ w ∈ outsiders G Q x, z ≠ w → G.Adj z w := by
    by_cases uv : u = v
    · obtain ⟨r,l,no⟩ := (h.center i).missing j xc m cu
      have xr : x ≠ r := fun e => no (e ▸ (mem_outsiders.mp m).1)
      obtain ⟨w,t,rw,_,_,f⟩ := (h.center i).pair l xr
      have uw : u ≠ w := fun e => no (e.symm ▸ rw)
      obtain ⟨z,p,zu,_,sees⟩ := third_outsider m t uw size a f
      exact ⟨z,p,zu,fun e => zu (e.trans uv.symm),sees⟩
    exact third_outsider m n uv size a b
  obtain ⟨z,p,zu,zv,sees⟩ := pick
  refine ⟨z,p,?_,sees⟩
  intro y t e
  rw [eq,mem_insert,mem_singleton] at t
  exact t.elim (fun yc => zu (onlyC z p (yc ▸ e))) (fun yd => zv (onlyD z p (yd ▸ e)))

end Erdos151.FourSplit
