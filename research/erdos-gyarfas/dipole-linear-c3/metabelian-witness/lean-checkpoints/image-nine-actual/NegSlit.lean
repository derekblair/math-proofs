import CodedAssembly
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

namespace NineAdapter.NegativeSlit
open SignedSlitRows SlitRealizedProfile AtlasTraceCheck
variable {G : Type} [AddCommGroup G]

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def chosenBad (T : G ≃+ G) (a b : G) : List G := [0 - b, T a - b - T b, T a, T b, T a + b + T b, 0 - a, 0 - a + T a - T b, 0 - a + T a + b]
def coordinates (T : G ≃+ G) (a b x : G) (i : Fin 6) : G :=
  [x, x + b + T b, x - a + b, T x + b, T x - T a + b + T b, T x - T a].getD i.val 0

theorem avoidBad (T : G ≃+ G) (a b : G) (large : 9 ≤ Nat.card (image T)) :
    ∃ x : G, displacement T x ∉ chosenBad T a b := by
  classical
  by_contra! H
  let f : image T → (chosenBad T a b).toFinset := fun y =>
    ⟨y.val, List.mem_toFinset.mpr (by
      obtain ⟨x,hx⟩ := y.property
      exact hx ▸ H x)⟩
  have e : Function.Injective f := fun u v h => Subtype.ext (congrArg (fun z : ↥((chosenBad T a b).toFinset) => (z : G)) h)
  have card := Nat.card_le_card_of_injective f e
  have bound := List.toFinset_card_le (chosenBad T a b)
  have hs : Nat.card ↥((chosenBad T a b).toFinset) = (chosenBad T a b).toFinset.card := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_coe _
  rw [hs] at card
  change (chosenBad T a b).toFinset.card ≤ 8 at bound
  omega

theorem twice_eq_of_neg (T : G ≃+ G)
    (h : ∀ z : image T, ActualSlitImage.imageEquiv T z = -z) :
    ∀ z, T (T z) = z := by
  intro z
  have e := congrArg Subtype.val (h (⟨displacement T z,displacement_mem T z⟩ : image T))
  change T (T z-z) = -(T z-z) at e
  rw [map_sub] at e
  calc
    T (T z) = T (T z)-T z+T z := by abel
    _ = -(T z-z)+T z := by rw [e]
    _ = z := by abel

theorem distinctCoords (T : G ≃+ G) (a b x : G)
    (hab : a ≠ b) (hTaB : T a+b ≠ 0) (haTB : a+T b ≠ 0)
    (hsum : b+T b ≠ 0) (fresh : displacement T x ∉ chosenBad T a b) :
    Function.Injective (coordinates T a b x) := by
  have lt : ∀ i j : Fin 6, i.val < j.val → coordinates T a b x i ≠ coordinates T a b x j := by
    intro i j
    fin_cases i <;> fin_cases j <;> intro h <;> norm_num at h
    · intro e
      change x = x + b + T b at e
      have hz : b+T b = 0 := calc
        _ = (x + b + T b) - (x) := by abel
        _ = 0 := sub_eq_zero.mpr e.symm
      exact hsum hz
    · intro e
      change x = x - a + b at e
      have hz : a-b = 0 := calc
        _ = (x) - (x - a + b) := by abel
        _ = 0 := sub_eq_zero.mpr e
      exact hab (sub_eq_zero.mp hz)
    · intro e
      change x = T x + b at e
      have hz : displacement T x = 0 - b := by
        calc
          displacement T x = displacement T x + ((x) - (T x + b)) := by rw [sub_eq_zero.mpr e,add_zero]
          _ = _ := by unfold displacement; abel
      apply fresh
      rw [hz]
      simp [chosenBad]
    · intro e
      change x = T x - T a + b + T b at e
      have hz : displacement T x = T a - b - T b := by
        calc
          displacement T x = displacement T x + ((x) - (T x - T a + b + T b)) := by rw [sub_eq_zero.mpr e,add_zero]
          _ = _ := by unfold displacement; abel
      apply fresh
      rw [hz]
      simp [chosenBad]
    · intro e
      change x = T x - T a at e
      have hz : displacement T x = T a := by
        calc
          displacement T x = displacement T x + ((x) - (T x - T a)) := by rw [sub_eq_zero.mpr e,add_zero]
          _ = _ := by unfold displacement; abel
      apply fresh
      rw [hz]
      simp [chosenBad]
    · intro e
      change x + b + T b = x - a + b at e
      have hz : a+T b = 0 := calc
        _ = (x + b + T b) - (x - a + b) := by abel
        _ = 0 := sub_eq_zero.mpr e
      exact haTB hz
    · intro e
      change x + b + T b = T x + b at e
      have hz : displacement T x = T b := by
        calc
          displacement T x = displacement T x + ((x + b + T b) - (T x + b)) := by rw [sub_eq_zero.mpr e,add_zero]
          _ = _ := by unfold displacement; abel
      apply fresh
      rw [hz]
      simp [chosenBad]
    · intro e
      change x + b + T b = T x - T a + b + T b at e
      have hz : displacement T x = T a := by
        calc
          displacement T x = displacement T x + ((x + b + T b) - (T x - T a + b + T b)) := by rw [sub_eq_zero.mpr e,add_zero]
          _ = _ := by unfold displacement; abel
      apply fresh
      rw [hz]
      simp [chosenBad]
    · intro e
      change x + b + T b = T x - T a at e
      have hz : displacement T x = T a + b + T b := by
        calc
          displacement T x = displacement T x + ((x + b + T b) - (T x - T a)) := by rw [sub_eq_zero.mpr e,add_zero]
          _ = _ := by unfold displacement; abel
      apply fresh
      rw [hz]
      simp [chosenBad]
    · intro e
      change x - a + b = T x + b at e
      have hz : displacement T x = 0 - a := by
        calc
          displacement T x = displacement T x + ((x - a + b) - (T x + b)) := by rw [sub_eq_zero.mpr e,add_zero]
          _ = _ := by unfold displacement; abel
      apply fresh
      rw [hz]
      simp [chosenBad]
    · intro e
      change x - a + b = T x - T a + b + T b at e
      have hz : displacement T x = 0 - a + T a - T b := by
        calc
          displacement T x = displacement T x + ((x - a + b) - (T x - T a + b + T b)) := by rw [sub_eq_zero.mpr e,add_zero]
          _ = _ := by unfold displacement; abel
      apply fresh
      rw [hz]
      simp [chosenBad]
    · intro e
      change x - a + b = T x - T a at e
      have hz : displacement T x = 0 - a + T a + b := by
        calc
          displacement T x = displacement T x + ((x - a + b) - (T x - T a)) := by rw [sub_eq_zero.mpr e,add_zero]
          _ = _ := by unfold displacement; abel
      apply fresh
      rw [hz]
      simp [chosenBad]
    · intro e
      change T x + b = T x - T a + b + T b at e
      have hz : T a-T b = 0 := calc
        _ = (T x + b) - (T x - T a + b + T b) := by abel
        _ = 0 := sub_eq_zero.mpr e
      exact hab (T.injective (sub_eq_zero.mp hz))
    · intro e
      change T x + b = T x - T a at e
      have hz : T a+b = 0 := calc
        _ = (T x + b) - (T x - T a) := by abel
        _ = 0 := sub_eq_zero.mpr e
      exact hTaB hz
    · intro e
      change T x - T a + b + T b = T x - T a at e
      have hz : b+T b = 0 := calc
        _ = (T x - T a + b + T b) - (T x - T a) := by abel
        _ = 0 := sub_eq_zero.mpr e
      exact hsum hz
  intro i j e
  by_cases h : i.val < j.val
  · exact (lt i j h e).elim
  by_cases h' : j.val < i.val
  · exact (lt j i h' e.symm).elim
  exact Fin.ext (by omega)

def letters : List Nat := [2,0,1,0,1,2,0,1,2,1,0,1,0,2,1,0]

def descriptor (i : Fin 16) : (Bool × Bool) × Fin 6 :=
  [((false,false),0),((true,true),0),((false,true),0),((true,true),3),
   ((false,true),3),((true,true),1),((false,false),1),((true,false),1),
   ((false,false),4),((true,true),4),((false,true),2),((true,true),2),
   ((false,true),5),((true,true),5),((false,false),5),((true,false),0)].getD i.val ((false,false),0)

def vertex (T : G ≃+ G) (a b x : G) (i : Fin 16) : Cell G :=
  ((descriptor i).1.1, (descriptor i).1.2, coordinates T a b x (descriptor i).2)

def around (i : Fin 16) : Fin 16 := ⟨(i.val+1)%16,Nat.mod_lt _ (by decide)⟩

theorem descriptorInj : ∀ i j : Fin 16, descriptor i = descriptor j → i=j := by decide

theorem vertexInj (T : G ≃+ G) (a b x : G)
    (eqc : Function.Injective (coordinates T a b x)) :
    Function.Injective (vertex T a b x) := by
  intro i j h
  apply descriptorInj i j
  apply Prod.ext
  · exact congrArg (fun z : Cell G => (z.1,z.2.1)) h
  · exact eqc (congrArg (fun z : Cell G => z.2.2) h)

theorem legalLetters : ∀ i : Fin 16,
    letters.getD i.val 0 ≤ 2 ∧ (letters.getD i.val 0 = 2 →
      (descriptor i).1.1 = (descriptor i).1.2) := by decide

theorem actualEdges (T : G ≃+ G) (a b x : G) (hTT : ∀ z, T (T z)=z) (i : Fin 16) :
    adjacency T a b (vertex T a b x i) (vertex T a b x (around i)) := by
  have hInv : ∀ z, T.symm z = T z := by
    intro z
    apply T.injective
    rw [T.apply_symm_apply,hTT]
  refine ⟨letters.getD i.val 0,legalLetters i,?_⟩
  fin_cases i <;> simp [letters,vertex,descriptor,coordinates,around,actualStep,
    hInv,map_add,map_sub,hTT] <;> abel

theorem rowOneC4 (T : G ≃+ G) (a b : G) (hb : b ≠ 0) (h : b+T b = 0) :
    MetabelianTape.ExistsDyadicCycle (adjacency T a b) := by
  let v (i : Fin 4) : Cell G := [(false,true,(0:G)),(true,true,b),(false,true,b),(true,true,0)].getD i.val (false,true,0)
  have ht : T b+b = 0 := (add_comm _ _).trans h
  refine ⟨0,v,?_,?_⟩
  · intro i j he
    fin_cases i <;> fin_cases j <;> simp_all [v, Prod.mk.injEq]
  · intro i
    fin_cases i
    · exact ⟨1,by simp [legal,v],by simp [actualStep,v]⟩
    · exact ⟨0,by simp [legal,v],rfl⟩
    · exact ⟨1,by simp [legal,v],by simp [actualStep,v,ht]⟩
    · exact ⟨0,by simp [legal,v],rfl⟩

theorem negUnequalSlit (T : G ≃+ G) (a b : G)
    (hneg : ∀ z : image T, ActualSlitImage.imageEquiv T z = -z)
    (hneq : displacement T a ≠ displacement T b)
    (hb : b ≠ 0) (large : 9 ≤ Nat.card (image T)) :
    MetabelianTape.ExistsDyadicCycle (adjacency T a b) := by
  have hTT := twice_eq_of_neg T hneg
  by_cases hs : b+T b = 0
  · exact rowOneC4 T a b hb hs
  have hTaB : T a+b ≠ 0 := by
    intro h
    have bNeg : b = -T a := eq_neg_of_add_eq_zero_right h
    have TbNeg : T b = -a := by rw [bNeg,map_neg,hTT]
    apply hneq
    unfold displacement
    rw [TbNeg,bNeg]
    abel
  have haTB : a + T b ≠ 0 := by
    intro h
    apply hTaB
    apply T.injective
    rw [map_add,hTT,map_zero]
    exact h
  obtain ⟨x,hx⟩ := avoidBad T a b large
  have ha : a ≠ b := fun e => hneq (congrArg (displacement T) e)
  exact ⟨2,vertex T a b x,vertexInj T a b x (distinctCoords T a b x ha hTaB haTB hs hx),
    actualEdges T a b x hTT⟩

#print axioms avoidBad
#print axioms negUnequalSlit
end NineAdapter.NegativeSlit
