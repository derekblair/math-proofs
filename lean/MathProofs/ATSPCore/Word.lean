import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.List.Permutation

/-! Cost semantics for a permutation read by a finite-state machine.
An absent cost forbids the transition. -/
noncomputable section
namespace ATSPCore.Word
open Finset
open scoped Classical
variable {V Q : Type}

def Le (x : Option ℤ) (b : ℤ) := ∃ c, x = some c ∧ c ≤ b

def better : Option ℤ → Option ℤ → Option ℤ
  | none, y => y
  | x, none => x
  | some x, some y => some (min x y)

def combine : Option ℤ → Option ℤ → Option ℤ
  | some x, some y => some (x+y)
  | _, _ => none

def best (S : Finset V) (f : V → Option ℤ) :=
  S.toList.foldr (fun v acc => better (f v) acc) none

lemma le_better (x y : Option ℤ) (b : ℤ) :
    Le (better x y) b ↔ Le x b ∨ Le y b := by
  cases x <;> cases y <;> simp [Le,better,min_le_iff]

lemma le_combine (x y : Option ℤ) (b : ℤ) :
    Le (combine x y) b ↔ ∃ i j, Le x i ∧ Le y j ∧ i+j ≤ b := by
  constructor
  · rintro ⟨c,h,hb⟩
    cases x with
    | none => simp [combine] at h
    | some u =>
      cases y with
      | none => simp [combine] at h
      | some v =>
        have eq : u+v=c := Option.some.inj h
        exact ⟨u,v,⟨u,rfl,le_rfl⟩,⟨v,rfl,le_rfl⟩,eq.trans_le hb⟩
  · rintro ⟨i,j,⟨u,rfl,hu⟩,⟨v,rfl,hv⟩,h⟩
    exact ⟨u+v,rfl,by omega⟩

lemma le_best (S : Finset V) (f : V → Option ℤ) (b : ℤ) :
    Le (best S f) b ↔ ∃ v ∈ S, Le (f v) b := by
  suffices h : ∀ l : List V, Le (l.foldr (fun v acc => better (f v) acc) none) b ↔
      ∃ v ∈ l, Le (f v) b by simpa [best] using h S.toList
  intro l
  induction l with
  | nil => simp [Le]
  | cons v l ih => simp [le_better,ih]

abbrev Step (V Q : Type) := Q → V → Q → Option ℤ

variable (w : Step V Q)

def Run : List V → Q → Q → ℤ → Prop
  | [], x, y, c => x = y ∧ c = 0
  | u::l, x, y, c => ∃ z i j, w x u z = some i ∧ Run l z y j ∧ c = i+j

lemma run_append (l r : List V) (x y : Q) (b : ℤ) :
    Run w (l++r) x y b ↔ ∃ z i j, Run w l x z i ∧ Run w r z y j ∧ b = i+j := by
  induction l generalizing x b with
  | nil => simp [Run]
  | cons u l ih =>
    rw [List.cons_append,Run]
    constructor
    · rintro ⟨v,a,c,h₁,h₂,rfl⟩
      obtain ⟨z,i,j,h₃,h₄,rfl⟩ := (ih _ _).mp h₂
      exact ⟨z,a+i,j,⟨v,a,i,h₁,h₃,rfl⟩,h₄,(add_assoc ..).symm⟩
    · rintro ⟨z,i,j,h₁,h₂,rfl⟩
      obtain ⟨v,a,c,h₃,h₄,rfl⟩ := h₁
      exact ⟨v,a,c+j,h₃,(ih _ _).mpr ⟨z,c,j,h₄,h₂,rfl⟩,add_assoc ..⟩

def Order (S : Finset V) (l : List V) := l.Nodup ∧ ∀ v, v ∈ l ↔ v ∈ S

lemma order_length {l : List V} {S : Finset V} (h : Order S l) : l.length = S.card := by
  have e : l.toFinset = S := by ext u; simp [h.2]
  rw [← e,List.toFinset_card_of_nodup h.1]

def Feasible (S : Finset V) (x y : Q) (b : ℤ) :=
  ∃ l c, Order S l ∧ Run w l x y c ∧ c ≤ b

lemma split (S : Finset V) (x y : Q) (b : ℤ) (p : ℕ) (hp : p ≤ S.card) :
    Feasible w S x y b ↔ ∃ A ∈ S.powersetCard p, ∃ z i j,
      Feasible w A x z i ∧ Feasible w (S \ A) z y j ∧ i+j ≤ b := by
  constructor
  · rintro ⟨l,c,hl,hw,hc⟩
    let a := l.take p
    let r := l.drop p
    have e : a++r = l := List.take_append_drop ..
    have ha : Order S (a++r) := e.symm ▸ hl
    obtain ⟨nd,mem⟩ := ha
    rw [List.nodup_append] at nd
    simp only [List.mem_append] at mem
    have sub : a.toFinset ⊆ S := fun u hu => (mem _).mp (.inl (List.mem_toFinset.mp hu))
    have size : a.toFinset.card = p := by
      rw [List.toFinset_card_of_nodup nd.1]
      simp [a,order_length hl,Nat.min_eq_left hp]
    rw [← e,run_append] at hw
    obtain ⟨z,i,j,h₁,h₂,rfl⟩ := hw
    refine ⟨a.toFinset,mem_powersetCard.mpr ⟨sub,size⟩,z,i,j,
      ⟨a,i,⟨nd.1,by simp⟩,h₁,le_rfl⟩,⟨r,j,⟨nd.2.1,?_⟩,h₂,le_rfl⟩,hc⟩
    intro u
    rw [mem_sdiff,List.mem_toFinset,← mem]
    exact ⟨fun hr => ⟨.inr hr,fun ht => nd.2.2 _ ht _ hr rfl⟩,fun h => h.1.resolve_left h.2⟩
  · rintro ⟨A,hA,z,i,j,⟨l,a,⟨nl,ml⟩,h₁,ha⟩,⟨r,c,⟨nr,mr⟩,h₂,hc⟩,h⟩
    have sub := (mem_powersetCard.mp hA).1
    refine ⟨l++r,a+c,?_,(run_append ..).mpr ⟨z,a,c,h₁,h₂,rfl⟩,by omega⟩
    simp only [Order,List.nodup_append,nl,nr,List.mem_append,ml,mr,mem_sdiff]
    grind

end ATSPCore.Word
