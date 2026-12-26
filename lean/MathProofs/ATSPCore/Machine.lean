import MathProofs.ATSPCore.Packing
import MathProofs.ATSPCore.Midpoint
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod

/-! The path state is coded by the number of completed paths and the
previous label. The explicit pending list makes correctness independent
of irrelevant encodings of the same state. -/
noncomputable section
namespace ATSPCore.Packing
open Finset
open scoped Classical
variable {V I : Type}

def pending : List V → Option V → List (V × V)
  | [], _ => []
  | s::l, z => (s,z.getD s)::initial l

variable (es : List V) (Q : Finset V)
def states : Finset (List (V × V)) :=
  (univ : Finset (Fin (es.length+1) × Option ↥Q)).image
    fun p => pending (es.drop p.1.val) (p.2.map Subtype.val)

abbrev State := ↥(states es Q)

theorem state_bound : Fintype.card (State es Q) ≤ (es.length+1) * (Q.card+1) := by
  rw [Fintype.card_coe]
  exact card_image_le.trans (by simp)

lemma state_at (k : ℕ) (z : Option ↥Q) : pending (es.drop k) (z.map Subtype.val) ∈ states es Q := by
  have all (n : ℕ) (h : n ≤ es.length) : pending (es.drop n) (z.map Subtype.val) ∈ states es Q :=
    mem_image.mpr ⟨(⟨n,Nat.lt_succ_of_le h⟩,z),mem_univ _,rfl⟩
  by_cases h : k ≤ es.length
  · exact all _ h
  simpa [List.drop_eq_nil_of_le (le_of_not_ge h)] using all es.length le_rfl

def beginState : State es Q :=
  ⟨initial es,by
    have h := state_at es Q 0 none
    rw [List.drop_zero] at h
    have eq : pending es none = initial es := by cases es <;> rfl
    exact eq ▸ h⟩

def endState : State es Q :=
  ⟨[],by simpa [pending] using state_at es Q es.length none⟩

variable {es Q} {T : Finset V} {B : Finset (V × V)} {N : Network V I}

lemma advance_mem {s x y : V} {l : List (V × V)} (h : (s,x)::l ∈ states es Q) (hy : y ∈ Q) :
    advance T s y l ∈ states es Q := by
  obtain ⟨⟨k,z⟩,_,eq⟩ := mem_image.mp h
  change pending (es.drop k.val) (z.map Subtype.val) = (s,x)::l at eq
  cases e : es.drop k.val with
  | nil => rw [e,pending] at eq; contradiction
  | cons v r =>
    rw [e,pending] at eq
    obtain ⟨a,b⟩ := List.cons.inj eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj a
    subst l
    unfold advance
    split
    · have hd : es.drop (k.val+1) = r := by rw [← List.drop_drop,e]; rfl
      have h' := state_at es Q (k.val+1) none
      rw [hd] at h'
      have e' : pending r none = initial r := by cases r <;> rfl
      exact e' ▸ h'
    have h' := state_at es Q k.val (some ⟨y,hy⟩)
    rw [e] at h'
    exact h'

def step (N : Network V I) (T : Finset V) (B : Finset (V × V)) :
    Word.Step V (State es Q) := fun q y q' =>
  match q.val with
  | [] => none
  | (s,x)::l =>
    if N.direct x y ∧ (y ∈ T → Pair B s y) ∧ q'.val = advance T s y l
      then some (N.price x y) else none

theorem run_iff (q : State es Q) (r : List V) (c : ℤ) (mem : ∀ u ∈ r, u ∈ Q) :
    Word.Run (step N T B) r q (endState es Q) c ↔ Read N T B q.val r c := by
  induction r generalizing q c with
  | nil =>
    rw [Word.Run]
    constructor
    · rintro ⟨rfl,rfl⟩
      exact .done
    intro h
    suffices aux : ∀ l, Read N T B l [] c → l = [] ∧ c = 0 by
      obtain ⟨a,b⟩ := aux _ h
      exact ⟨Subtype.ext a,b⟩
    intro l hl
    cases hl
    exact ⟨rfl,rfl⟩
  | cons y r ih =>
    have hy := mem y (by simp)
    have hr : ∀ u ∈ r, u ∈ Q := fun u hu => mem u (List.mem_cons_of_mem _ hu)
    rw [Word.Run]
    constructor
    · rintro ⟨p,i,j,he,hj,rfl⟩
      have a := (ih p j hr).mp hj
      unfold step at he
      cases eq : q.val with
      | nil => simp [eq] at he
      | cons u l =>
        obtain ⟨s,x⟩ := u
        rw [eq] at he
        change (if N.direct x y ∧ (y ∈ T → Pair B s y) ∧ p.val = advance T s y l
          then some (N.price x y) else none) = some i at he
        split at he
        next ok =>
          obtain ⟨d,b,e⟩ := ok
          rw [e] at a
          obtain rfl := Option.some.inj he
          exact .more d b a
        contradiction
    intro h
    obtain ⟨l,hl⟩ := q
    change Read N T B l _ _ at h
    cases h with
    | @more s x _ l _ j ok pin tail =>
      let p : State es Q := ⟨advance T s y l,advance_mem hl hy⟩
      exact ⟨p,N.price x y,j,by simp [step,ok,p]; exact pin,(ih p j hr).mpr tail,rfl⟩

variable [Fintype V] (N : Network V I) (P : Parts V) (B : Finset (V × V))

def solve (es : List V) (k : ℕ) :=
  Word.solve (step N P.sinks B) k P.letters (beginState es P.letters) (endState es P.letters)

theorem solve_iff (e : Word.Order P.exits es) (proper : Proper P B)
    (k : ℕ) (size : P.letters.card ≤ 2^k) (d : ℤ) :
    Word.Le (solve N P B es k) d ↔ Routed N P B d := by
  rw [solve,Word.correct _ _ _ _ _ _ size,packed_iff e proper,Word.Feasible]
  apply exists_congr
  intro r
  apply exists_congr
  intro c
  apply and_congr_right
  intro ho
  rw [run_iff _ _ _ (fun u hu => (ho.2 u).mp hu)]
  rfl

end ATSPCore.Packing
