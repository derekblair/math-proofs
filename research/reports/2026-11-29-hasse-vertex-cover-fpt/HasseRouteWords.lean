import HasseUnaryRoute
import HasseStepActions

/-! Read the action words at the local source of a packed instruction.
The word includes the digit of a failed read. Neither jump addresses
nor a change of the surrounding stacks affects the digits. -/
namespace HasseCounting.Stack.Packed
open Replay.Actions

variable {K K' L L' : Type} [DecidableEq K] [DecidableEq K']

theorem mount_stamp (ρ : Rename K K') (g : L → L') (rest : Store K')
    (c : Code K L) (s : Store K) :
    stamp (c.mount ρ.map g) (ρ.embed rest s) = stamp c s := by
  suffices (actions (c.mount ρ.map g) (ρ.embed rest s)).map Prod.snd =
      (actions c s).map Prod.snd by rw [stamp,stamp,this]
  induction c generalizing s with
  | jump | halt => rfl
  | put k b q ih =>
    simp only [Code.mount,actions,Rename.embed_map,List.map_cons]
    rw [ρ.embed_update,ih]
  | take k f ih =>
    simp only [Code.mount,actions,Rename.embed_map,List.map_cons]
    rw [ρ.embed_update,ih]

theorem jump_stamp (g : L → L') (c : Code K L) (s : Store K) :
    stamp (c.mount (fun k => k) g) s = stamp c s :=
  mount_stamp (Rename.id K) g s c s

namespace Route

variable {p q : Flow K} {xs ys : List ℕ}

/-- The same list works for every placement, including the back edge
of an enclosing loop. Only the point function and the duration matter. -/
def Spells (r : Route p) (zs : List ℕ) : Prop :=
  zs.length = r.ticks ∧ ∀ {J : Type} (addr : p.Lbl → J) (next : J) (j : ℕ), j < r.ticks →
    zs[j]? = some (stamp (p.code addr next (r.point j).1) (unpack (r.point j).2))

theorem Spells.join {u : Route p} {v : Route q} (a : u.Spells xs) (b : v.Spells ys) :
    (u.join v).Spells (xs ++ ys) := by
  refine ⟨by rw [List.length_append,a.1,b.1] <;> rfl,?_⟩
  intro J addr next j lt
  change j < u.ticks + v.ticks at lt
  dsimp only [Route.join]
  by_cases left : j < u.ticks
  · rw [ite_eq_left left,List.getElem?_append_left (by rw [a.1]; exact left)]
    exact a.2 (fun x => addr (.inl x)) (q.entry (fun x => addr (.inr x)) next) j left
  · rw [ite_eq_right left,List.getElem?_append_right (by rw [a.1]; omega),a.1]
    exact b.2 (fun x => addr (.inr x)) next (j-u.ticks) (by omega)

theorem Spells.repack {u : Route p} (h : u.Spells xs) {n : ℕ} (eq : u.ticks = n)
    (s : Memory K) : (⟨n,s,u.point⟩ : Route p).Spells xs := by
  refine ⟨h.1.trans eq,?_⟩
  intro J addr next j lt
  exact h.2 addr next j (lt.trans_eq eq.symm)

end Route

def runWords (n z : ℕ) := List.replicate n z ++ [5]

private theorem flat_words (c : Code K Bool) (n z : ℕ) (state : ℕ → Memory K)
    (each : ∀ j ≤ n, stamp c (unpack (state j)) = if n-j = 0 then 5 else z) :
    (flat c n state).Spells (runWords n z) := by
  refine ⟨by simp [runWords,flat],?_⟩
  intro J addr next j lt
  change j < n+1 at lt
  simp only [flat,Flow.code,jump_stamp,each j (by omega),runWords]
  by_cases live : j < n
  · rw [ite_eq_right (by omega),List.getElem?_append_left (by simpa using live),
      List.getElem?_eq_getElem (by simpa using live),List.getElem_replicate]
  · rw [ite_eq_left (by omega),List.getElem?_append_right (by rw [List.length_replicate]; omega),
      List.length_replicate,show j-n = 0 by omega] <;> rfl

theorem drop_words (X : K) (x : ℕ) (s : Memory K) :
    (dropRoute X x s).Spells (runWords x 7) := by
  apply flat_words
  intro j _
  simp only [stamp,dropAllCode,actions,unpack_marks,Function.update_self]
  cases (x-j) <;> rfl

theorem move_words {X Y : K} (ne : X ≠ Y) (x y : ℕ) (s : Memory K) :
    (moveRoute X Y x y s).Spells (runWords x 39) := by
  apply flat_words
  intro j _
  simp only [stamp,allCode,actions,unpack_marks,Function.update_of_ne ne,Function.update_self]
  cases (x-j) <;> rfl

theorem fork_words {X T Y : K} (ht : X ≠ T) (hy : X ≠ Y) (x y : ℕ) (s : Memory K) :
    (forkRoute X T Y x y s).Spells (runWords x 199) := by
  apply flat_words
  intro j _
  simp only [stamp,forkCode,actions,unpack_marks,Function.update_of_ne ht,
    Function.update_of_ne hy,Function.update_self]
  cases (x-j) <;> rfl

theorem push_words (X : K) (x : ℕ) (s : Memory K) :
    (pushRoute X x s).Spells [9] := by
  refine ⟨rfl,?_⟩
  intro J addr next j lt
  change j < 1 at lt
  rw [show j = 0 by omega] <;> rfl

end HasseCounting.Stack.Packed
