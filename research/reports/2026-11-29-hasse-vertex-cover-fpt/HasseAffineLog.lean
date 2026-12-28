import HasseFrontIssue
import HasseStepProjection

/-! From the stack operations of a band to its complete chronological
sequence of compiled edges, including the final transition to halt. -/
namespace HasseCounting.Stack.Replay.Batch
open Actions

variable {K L : Type} [DecidableEq K] {P : Program K L}
    {a b c : Option L} {s t u : Store K} {xs ys : List ℕ}

def Follows (P : Program K L) (a : Option L) (s : Store K)
    (b : Option L) (t : Store K) (zs : List ℕ) : Prop :=
  ∃ es, Linked P (cfg a s) es (cfg b t) ∧ es.map (edgeStamp P) = zs

theorem Follows.nil : Follows P a s a s [] := ⟨[],rfl,rfl⟩

theorem Follows.append (h : Follows P a s b t xs) (g : Follows P b t c u ys) :
    Follows P a s c u (xs ++ ys) := by
  obtain ⟨es,l,rfl⟩ := h
  obtain ⟨fs,k,rfl⟩ := g
  exact ⟨_,l.append k,by rw [List.map_append]⟩

def word (ds : Path K) := number (ds.map Prod.snd).reverse

theorem follows_one {l : L} {ds : Path K} (h : Effect (P l) s t b ds) :
    Follows P (some l) s b t [word ds] := by
  refine ⟨[(cfg (some l) s, cfg b t)], ⟨rfl,?_,rfl⟩,?_⟩
  · change some (Turing.TM2.stepAux (compile (P l)) none s) = some (cfg b t)
    rw [compile_exact,h.1]
  · change [stamp (P l) s] = _
    rw [stamp,h.2] <;> rfl

theorem follows_repeat {l : L} {ds : Path K} {n : ℕ}
    (h : Frames (P l) s t (some l) ds n) :
    Follows P (some l) s (some l) t (List.replicate n (word ds)) := by
  obtain ⟨r,rfl,rfl,f⟩ := h
  induction n with
  | zero => exact .nil
  | succ n ih =>
    -- Use chronological order, placing the last edge on the right.
    rw [Nat.succ_eq_add_one, List.replicate_add]
    exact (ih fun i lt => f i (by omega)).append (follows_one (f n (by omega)))

/-- False negatives only disable compression. In particular a
recognizer need not compare labels in an unused recursive branch. -/
structure MatchPC (L : Type) where
  same : L → L → Bool
  sound : ∀ {a b}, same a b = true → a = b

def back (eq : MatchPC L) (l : L) : Option L → Bool
  | none => false
  | some j => eq.same j l

theorem back_eq {eq : MatchPC L} {l : L} (ok : back eq l b = true) : b = some l := by
  cases b with
  | none => contradiction
  | some j => exact congrArg some (eq.sound ok)

abbrev Band := Span × ℕ
abbrev Row := List Band

def expand (i : ℕ) (r : Row) : List ℕ :=
  r.flatMap fun e => List.replicate (e.1.size i) e.2

def capacity (s : File K) (ds : Path K) : Span :=
  let counts := ds.filterMap fun e =>
    if e.2.val < 3 then (read e.1 s).head?.map Prod.snd else none
  match counts with
  | [] => Span.one
  | a :: rest => rest.foldl (fun x y => if y.base < x.base then y else x) a

abbrev Chunk (K L : Type) := Option L × File K × Band

/-- The first traversal only suggests a count. Check the whole
family separately, including the label to which control returns. -/
def many (P : Program K L) (eq : MatchPC L) (m : ℕ) (l : L)
    (s : File K) (n : Span) : Option (Chunk K L) :=
  if n.positive m then
    match compiledIssue P l m n s with
    | some (j,t,ds) => if back eq l j then some (some l,t,n,word ds) else none
    | none => none
  else none

def band (P : Program K L) (eq : MatchPC L) (m : ℕ) (l : L) (s : File K) :
    Option (Chunk K L) :=
  match compiledIssue P l m Span.one s with
  | none => none
  | some (j,t,ds) =>
    let n := capacity s ds
    let single : Chunk K L := (j,t,Span.one,word ds)
    -- Do not traverse the instruction again if even its first return
    -- misses the label. The repeated traversal still checks its own PC.
    if 1 < n.base ∧ back eq l j = true then
      some ((many P eq m l s n).getD single)
    else some single

def BandOK (P : Program K L) (m : ℕ) (l : L) (s : File K) (r : Chunk K L) : Prop :=
  ∀ i ≤ m, Follows P (some l) (memory s i) r.1 (memory r.2.1 i)
    (List.replicate (r.2.2.1.size i) r.2.2.2)

theorem many_ok {eq : MatchPC L} {m : ℕ} {l : L} {v : File K} {n : Span} {r : Chunk K L}
    (ok : many P eq m l v n = some r) : BandOK P m l v r := by
  unfold many at ok
  split at ok
  · rename_i pos
    rw [compiledIssue_eq P l m n v (Span.pos pos (Nat.zero_le m))] at ok
    cases h : issue m n (P l) v with
    | none => rw [h] at ok; contradiction
    | some x =>
      obtain ⟨j,w,ds⟩ := x
      rw [h] at ok
      dsimp only at ok
      split at ok
      · rename_i hit
        cases ok
        rw [back_eq hit] at h
        exact fun _ le => follows_repeat (issue_frames le (Span.pos pos le) _ h)
      · contradiction
  · contradiction

theorem band_ok {eq : MatchPC L} {m : ℕ} {l : L} {v : File K} {r : Chunk K L}
    (ok : band P eq m l v = some r) : BandOK P m l v r := by
  unfold band at ok
  rw [compiledIssue_eq P l m Span.one v (by decide)] at ok
  cases h : issue m Span.one (P l) v with
  | none => rw [h] at ok; contradiction
  | some x =>
    obtain ⟨j,w,ds⟩ := x
    have single : BandOK P m l v (j,w,Span.one,word ds) := by
      intro i le
      have pos : 0 < Span.one.val i := by simp [Span.val, Span.one]
      have f := issue_frames le pos _ h
      have sz : Span.one.size i = 1 := by simp [Span.size, Span.val, Span.one]
      rw [sz] at f
      change Follows P _ _ j (memory w i) (List.replicate (Span.one.size i) (word ds))
      rw [sz]
      exact follows_one f.first
    rw [h] at ok
    dsimp only at ok
    split at ok
    · cases h' : many P eq m l v (capacity v ds) with
      | none => rw [h'] at ok; cases ok; exact single
      | some z => rw [h'] at ok; cases ok; exact many_ok h'
    · cases ok; exact single

end HasseCounting.Stack.Replay.Batch
