import HaarClassElevenWord
import Mathlib.GroupTheory.Nilpotent
import Mathlib.Tactic.Group
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-! The reduced-walk extraction and port transport are adapted from the
HaarReducedWalkCycle and HaarAnyPorts modules of the existing class-seven dossier. -/
namespace HaarClassElevenGraph
open HaarClassElevenWord
set_option maxHeartbeats 8000000
set_option maxRecDepth 3000
set_option linter.unnecessarySeqFocus false
variable {G : Type*} [Group G]
def haarAdj (x y : G) (p q : Bool × G) : Prop :=
  if p.1 then q.1 = false ∧ (p.2=q.2 ∨ p.2=q.2*x ∨ p.2=q.2*y)
  else q.1 = true ∧ (q.2=p.2 ∨ q.2=p.2*x ∨ q.2=p.2*y)

def HasCycle (x y : G) (k : Nat) : Prop :=
  ∃ w : Fin k → Bool × G, Function.Injective w ∧
    ∀ i, haarAdj x y (w i) (w ⟨(i.val+1)%k,Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)

theorem extract (x y : G) (N : ℕ) (a : ℕ → Bool × G)
    (n4 : 4 ≤ N) (closed : a N=a 0)
    (edges : ∀ i<N, haarAdj x y (a i) (a (i+1)))
    (side : ∀ i≤N, (a i).1=decide (i%2=1))
    (noBounce : ∀ i, i+2≤N → a (i+2)≠a i) :
    ∃ k, 4≤k ∧ k≤N ∧ Even k ∧ HasCycle x y k := by
  classical
  let repeatAt (k : ℕ) := ∃ i : ℕ, 0<k ∧ i+k≤N ∧ a (i+k)=a i
  have e : ∃ k, repeatAt k := ⟨N,0,by simpa using And.intro (show 0<N by omega) (And.intro (le_refl N) closed)⟩
  have existsMin : ∃ k, repeatAt k ∧ ∀ q<k, ¬ repeatAt q :=
    ⟨Nat.find e,Nat.find_spec e,fun _ h => Nat.find_min e h⟩
  obtain ⟨k,⟨i,hpos,hN,hen⟩,kno⟩ := existsMin
  have parity : k%2=0 := by
    have hp := congrArg Prod.fst hen
    rw [side _ hN, side _ (by omega)] at hp
    by_contra h
    have u : k%2=1 := by omega
    by_cases z : i%2=1
    · have w : (i+k)%2≠1 := by omega
      simp [z,w] at hp
    · have w : (i+k)%2=1 := by omega
      simp [z,w] at hp
  have n2 : k≠2 := by
    intro h
    exact noBounce i (by omega) (by simpa [h] using hen)
  have h4 : 4≤k := by omega
  refine ⟨k,h4,by omega,⟨k/2,by omega⟩,?_,?_⟩
  · exact fun j => a (i+j.val)
  · constructor
    · intro j l eq
      apply Fin.ext
      by_contra he
      rcases lt_or_gt_of_ne he with lt|lt
      · apply kno (l.val-j.val) (by omega)
        refine ⟨i+j.val,by omega,by omega,?_⟩
        rw [show i+j.val+(l.val-j.val)=i+l.val by omega]
        exact eq.symm
      · apply kno (j.val-l.val) (by omega)
        refine ⟨i+l.val,by omega,by omega,?_⟩
        rw [show i+l.val+(j.val-l.val)=i+j.val by omega]
        exact eq
    · intro j
      change haarAdj x y (a (i+j.val)) (a (i+(j.val+1)%k))
      have h := edges (i+j.val) (by omega)
      by_cases hj : j.val+1<k
      · rw [Nat.mod_eq_of_lt hj,←Nat.add_assoc]; exact h
      · have jE : j.val+1=k := by omega
        rw [jE,Nat.mod_self,Nat.add_zero,←hen]
        rwa [Nat.add_assoc,jE] at h


def port (x y : G) (c : Port) : G :=
  if c = 0 then 1 else if c = 1 then x else y
def eval (x y : G) : Bool → List Port → G
  | _, [] => 1
  | plus, c::cs => (if plus then port x y c else (port x y c)⁻¹) * eval x y (!plus) cs

def label (i : Nat) : Port := W[i]?.getD 0
def signPort (x y : G) (i : Nat) (c : Port) : G :=
  if i%2=0 then port x y c else (port x y c)⁻¹
def path (x y : G) : Nat → G
  | 0 => 1
  | i+1 => path x y i * signPort x y i (label i)

theorem path_end (x y : G) : path x y 78 = eval x y true W := by
  norm_num [path,signPort,label,eval,port,W] <;> group

theorem good_adj (i : Nat) (hi : i+2≤78) : label i ≠ label (i+1) := by
  have h : ∀ j : Fin 77, label j.val ≠ label (j.val+1) := by decide
  exact h ⟨i,by omega⟩

theorem port_inj (x y : G) (u : x≠1) (v : y≠1) (w : x≠y) :
    Function.Injective (port x y) := by
  intro i j e
  fin_cases i <;> fin_cases j <;> simp_all [port]

theorem normalized (x y : G) (hclosed : eval x y true W = 1) (hx : x≠1) (hy : y≠1) (hxy : x≠y) :
    ∃ k, 4≤k ∧ k≤78 ∧ Even k ∧ HasCycle x y k := by
  let a (i : Nat) : Bool × G := (decide (i%2=1),path x y i)
  apply extract x y 78 a (by decide)
  · have e : path x y 78 = 1 := (path_end x y).trans hclosed
    change (false, path x y 78) = (false, 1)
    rw [e]
  · intro i _
    have f : (i+1)%2=1 ↔ i%2=0 := by omega
    have h3 (c : Port) : port x y c=1 ∨ port x y c=x ∨ port x y c=y := by
      fin_cases c <;> simp [port]
    obtain q|q|q := h3 (label i) <;>
      (by_cases ev : i%2=0
       · have o := f.mpr ev
         have no : i%2≠1 := by omega
         simp [haarAdj,a,path,signPort,ev,o,q]
       · have o : i%2=1 := by omega
         have np : (i+1)%2≠1 := by omega
         simp [haarAdj,a,path,signPort,o,np,q,mul_assoc])
  · intro i _; rfl
  · intro i hi eq
    have ee := congrArg Prod.snd eq
    change path x y (i+2)=path x y i at ee
    simp only [path,mul_assoc] at ee
    have et : signPort x y i (label i) * signPort x y (i+1) (label (i+1))=1 :=
      mul_left_cancel (ee.trans (mul_one _).symm)
    have eql : port x y (label i)=port x y (label (i+1)) := by
      by_cases ev : i%2=0
      · have np : (i+1)%2≠0 := by omega
        simpa [signPort,ev,np,mul_inv_eq_one] using et
      · have np : (i+1)%2=0 := by omega
        simpa [signPort,ev,np,inv_mul_eq_one] using et
    exact good_adj i hi (port_inj x y hx hy hxy eql)

def adj (r s t : G) (a b : Bool × G) : Prop :=
  if a.1 then b.1=false ∧ (a.2=b.2*r ∨ a.2=b.2*s ∨ a.2=b.2*t)
  else b.1=true ∧ (b.2=a.2*r ∨ b.2=a.2*s ∨ b.2=a.2*t)

def unnormalize (r : G) (p : Bool × G) : Bool × G :=
  (p.1,if p.1 then p.2*r else p.2)

theorem unnormalize_inj (r : G) : Function.Injective (unnormalize r) := by
  rintro ⟨a,x⟩ ⟨b,y⟩ h
  have e : a=b := congrArg Prod.fst h
  subst b
  have c := congrArg Prod.snd h
  have xy : x=y := by
    cases a
    · exact c
    · exact mul_right_cancel c
  exact Prod.ext rfl xy

theorem adj_map (r s t : G) {a b : Bool × G}
    (h : haarAdj (s*r⁻¹) (t*r⁻¹) a b) :
    adj r s t (unnormalize r a) (unnormalize r b) := by
  rcases a with ⟨a,x⟩
  rcases b with ⟨b,y⟩
  cases a <;> cases b <;> simp [haarAdj] at h
  · rcases h with e|e|e <;> simp [adj,unnormalize,e,mul_assoc]
  · rcases h with e|e|e <;> simp [adj,unnormalize,e,mul_assoc]

def HasPortCycle (r s t : G) (k : ℕ) : Prop :=
  ∃ w : Fin k → Bool × G, Function.Injective w ∧
    ∀ i, adj r s t (w i) (w ⟨(i.val+1)%k,Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)

theorem map_cycle (r s t : G) {k : ℕ} (h : HasCycle (s*r⁻¹) (t*r⁻¹) k) :
    HasPortCycle r s t k := by
  obtain ⟨w,i,a⟩ := h
  exact ⟨unnormalize r ∘ w,(unnormalize_inj r).comp i, fun j => adj_map r s t (a j)⟩

theorem as_three (r s t : G) (hr : r≠s) (ht : r≠t) (hs : s≠t) :
    s*r⁻¹≠1 ∧ t*r⁻¹≠1 ∧ s*r⁻¹≠t*r⁻¹ := by
  refine ⟨?_ ,?_,fun e => hs (mul_right_cancel e)⟩
  · intro e
    exact hr ((mul_inv_eq_one.mp e).symm)
  · intro e
    exact ht ((mul_inv_eq_one.mp e).symm)


theorem any_ports (r s t : G) (hclosed : eval (s*r⁻¹) (t*r⁻¹) true W = 1) (hr : r≠s) (ht : r≠t) (hs : s≠t) :
    ∃ k, 4≤k ∧ k≤78 ∧ Even k ∧ HasPortCycle r s t k := by
  obtain ⟨a,b,c⟩ := as_three r s t hr ht hs
  obtain ⟨k,l,u,e,v⟩ := normalized (s*r⁻¹) (t*r⁻¹) hclosed a b c
  exact ⟨k,l,u,e,map_cycle r s t v⟩

end HaarClassElevenGraph

#print axioms HaarClassElevenGraph.any_ports
