import HasseWordPath
import HasseAffineStep

/-! A word-driven interpreter. Obtain the addressed path from the
supplied digits, check the guard, then use the compiled label and
writes. An absent instruction or a wrong digit rejects the stream. -/
namespace HasseCounting.Stack.Replay.Batch
open Actions
variable {K L : Type} [DecidableEq K]

def reissue (P : Program K L) (l : L) (v : File K) (z : ℕ) : Option (Shot K L) :=
  (checkedPath (P l) v z).map fun ds => ⟨l,v,writePath P l v ds⟩

theorem reissue_eq (P : Program K L) (l : L) (v : File K) (z : ℕ) :
    reissue P l v z =
      if z = (expose P l v).code then some (expose P l v) else none := by
  have code : (expose P l v).code = stamp (P l) (memory v 0) := (expose_step P l v).2.2.symm
  rw [reissue,checked_path,code]
  by_cases hit : z = stamp (P l) (memory v 0)
  · rw [ite_eq_left hit,ite_eq_left hit,(literal_effect (P l) v).2] <;> rfl
  · rw [ite_eq_right hit,ite_eq_right hit] <;> rfl

def supply (P : Program K L) : List ℕ → State K L Tally → Option (State K L Tally)
  | [], s => some s
  | _ :: _, ⟨none,_,_⟩ => none
  | z :: zs, ⟨some l,v,a⟩ =>
    match reissue P l v z with
    | none => none
    | some x => supply P zs (x.commit a)

variable {P : Program K L} {es : List (Edge K L)} {t : Store K}
  {s u : State K L Tally} {zs : List ℕ}

/-- Every accepted prefix advances by exactly its length and leaves
the complete suffix, including both configurations at each step. -/
theorem OnLog.supply (h : OnLog P es t s) (ok : Batch.supply P zs s = some u) :
    OnLog P es t u ∧ s.acc.steps + zs.length = u.acc.steps ∧
      (es.drop s.acc.steps).map (edgeStamp P) =
        zs ++ (es.drop u.acc.steps).map (edgeStamp P) := by
  induction zs generalizing s with
  | nil => rw [Batch.supply] at ok; cases ok; exact ⟨h,rfl,rfl⟩
  | cons z zs ih =>
    obtain ⟨pc,v,a⟩ := s
    cases pc with
    | none => rw [Batch.supply] at ok; cases ok
    | some l =>
      rw [Batch.supply,reissue_eq] at ok
      by_cases hit : z = (expose P l v).code
      · rw [ite_eq_left hit] at ok
        obtain ⟨next,cut⟩ := h.expose
        obtain ⟨last,time,words⟩ := @ih _ next ok
        refine ⟨last,?_,?_⟩
        · rw [Shot.time] at time
          change a.steps + (z :: zs).length = _
          rw [List.length_cons]
          omega
        · change (es.drop a.steps).map (edgeStamp P) = _
          rw [cut,List.map_cons,(expose_step P l v).2.2,words,hit,List.cons_append]
      · rw [ite_eq_right hit] at ok
        contradiction

/-- Every suffix of the real execution is accepted through the first
halt, with no need for a claimed clock or return image. -/
theorem OnLog.supply_all (h : OnLog P es t s) :
    ∃ u, Batch.supply P ((es.drop s.acc.steps).map (edgeStamp P)) s = some u ∧ u.pc = none := by
  suffices ∀ (tail : List (Edge K L)) (r : State K L Tally), OnLog P es t r →
      es.drop r.acc.steps = tail →
      ∃ u, Batch.supply P (tail.map (edgeStamp P)) r = some u ∧ u.pc = none from
    this _ s h rfl
  intro tail
  induction tail with
  | nil =>
    intro r valid empty
    have len := congrArg List.length empty
    rw [List.length_drop,List.length_nil] at len
    have past : es.length ≤ r.acc.steps := by omega
    exact ⟨r,rfl,valid.halt_iff.mpr (le_antisymm valid.le past)⟩
  | cons e tail ih =>
    rintro ⟨pc,v,a⟩ valid eq
    cases pc with
    | none =>
      rw [valid.halt_iff.mp rfl,List.drop_eq_nil_of_le le_rfl] at eq
      cases eq
    | some l =>
      obtain ⟨next,cut⟩ := valid.expose
      obtain ⟨head,rest⟩ := List.cons.inj (eq.symm.trans cut)
      rw [head,List.map_cons,(expose_step P l v).2.2,Batch.supply,reissue_eq,ite_eq_left rfl]
      exact ih _ next rest.symm

end HasseCounting.Stack.Replay.Batch
