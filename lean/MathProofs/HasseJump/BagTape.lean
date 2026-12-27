import MathProofs.HasseJump.BagForest

/-! # A postorder code for binary tree decompositions

True pushes a leaf. False pops the right and left children in that
order and pushes their parent. Reading a valid tape is lossless.
-/

namespace HasseJump.Frontier.BagTree

abbrev Tape := List (Bool × List ℕ)

variable {V : Type} (f : V → ℕ)

def number : BagTree V → BagTree ℕ
  | .tip b => .tip (b.map f)
  | .fork b l r => .fork (b.map f) (number l) (number r)

def write : BagTree V → Tape
  | .tip b => [(true,b.map f)]
  | .fork b l r => write l ++ write r ++ [(false,b.map f)]

theorem mem_fork {l r : BagTree V} {b : List V} {e : Bool × List ℕ} :
    e ∈ write f (.fork b l r) ↔ (e ∈ write f l ∨ e ∈ write f r) ∨ e = (false,b.map f) := by
  simp only [write,List.mem_append,List.mem_singleton] <;> tauto

def push : Option (List (BagTree ℕ)) → Bool × List ℕ → Option (List (BagTree ℕ))
  | some s, (true,b) => some (.tip b :: s)
  | some (r :: l :: s), (false,b) => some (.fork b l r :: s)
  | _, _ => none

private def finish : Option (List (BagTree ℕ)) → Option (BagTree ℕ)
  | some [t] => some t
  | _ => none

def read (w : Tape) := finish (w.foldl push (some []))

theorem fold_write (T : BagTree V) (stack : List (BagTree ℕ)) :
    (write f T).foldl push (some stack) = some (number f T :: stack) := by
  induction T generalizing stack with
  | tip b => rfl
  | fork b l r il ir =>
    rw [write,List.foldl_append,List.foldl_append,il,ir] <;> rfl

theorem read_write (T : BagTree V) : read (write f T) = some (number f T) := by
  rw [read,fold_write] <;> rfl

private def pack : List (BagTree ℕ) → Tape
  | [] => []
  | t :: ts => pack ts ++ write id t

private theorem pack_push {s : Option (List (BagTree ℕ))} {e : Bool × List ℕ}
    {u : List (BagTree ℕ)} (h : push s e = some u) :
    ∃ t, s = some t ∧ pack u = pack t ++ [e] := by
  rcases e with ⟨a,b⟩
  cases s with
  | none => cases a <;> cases h
  | some s =>
    refine ⟨s,rfl,?_⟩
    cases a
    · rcases s with _ | ⟨r,_ | ⟨l,s⟩⟩
      · cases h
      · cases h
      · change some (.fork b l r :: s) = some u at h
        rw [← Option.some.inj h]
        simp [pack,write,List.append_assoc]
    · change some (.tip b :: s) = some u at h
      rw [← Option.some.inj h]
      simp [pack,write]

private theorem pack_fold (w : Tape) (s : Option (List (BagTree ℕ))) (u : List (BagTree ℕ))
    (h : w.foldl push s = some u) : ∃ t, s = some t ∧ pack u = pack t ++ w := by
  induction w generalizing s with
  | nil => exact ⟨u,h,(List.append_nil _).symm⟩
  | cons e w ih =>
    rw [List.foldl_cons] at h
    obtain ⟨v,hv,eq⟩ := ih _ h
    obtain ⟨t,ht,before⟩ := pack_push hv
    exact ⟨t,ht,by rw [eq,before,List.append_assoc,List.singleton_append]⟩

private theorem finish_ok {s : Option (List (BagTree ℕ))} {T : BagTree ℕ}
    (h : finish s = some T) : s = some [T] := by
  rcases s with _ | ts
  · cases h
  rcases ts with _ | ⟨a,_ | ⟨b,t⟩⟩
  · cases h
  · exact congrArg (fun x => some [x]) (show a = T from Option.some.inj h)
  · cases h

/-- Exactly the structural encodings are accepted. This does not test
edge coverage or vertex membership. -/
theorem read_iff (w : Tape) (T : BagTree ℕ) : read w = some T ↔ w = write id T := by
  constructor
  · intro h
    have doneStack : w.foldl push (some []) = some [T] := finish_ok h
    obtain ⟨s,hs,eq⟩ := pack_fold w _ _ doneStack
    have e : [] = s := Option.some.inj hs
    subst s
    simpa [pack] using eq.symm
  · rintro rfl
    rw [read_write]
    have same : number id T = T := by
      induction T with
      | tip b => simp [number]
      | fork b l r il ir => simp [number,il,ir]
    rw [same]

theorem look_number (T : BagTree V) (p : Path) :
    (number f T).look p = (T.look p).map f := by
  induction T generalizing p with
  | tip b => cases p <;> rfl
  | fork b l r il ir =>
    cases p with
    | nil => rfl
    | cons a p =>
      cases a
      · exact il p
      · exact ir p

def width (w : Tape) := maxList (w.map fun e => e.2.length) - 1

private theorem rows_le (T : BagTree V) (k : ℕ) :
    (∀ e ∈ write f T, e.2.length ≤ k) ↔ ∀ p, (T.look p).length ≤ k := by
  induction T with
  | tip b =>
    have eq : (∀ e ∈ write f (.tip b), e.2.length ≤ k) ↔ b.length ≤ k := by
      simp [write]
    rw [eq]
    constructor
    · intro h p
      cases p
      · exact h
      · exact Nat.zero_le _
    · exact fun h => h []
  | fork b l r il ir =>
    have eq : (∀ e ∈ write f (.fork b l r), e.2.length ≤ k) ↔
        ((∀ e ∈ write f l, e.2.length ≤ k) ∧ (∀ e ∈ write f r, e.2.length ≤ k)) ∧
        b.length ≤ k := by
      constructor
      · intro h
        have hb : (b.map f).length ≤ k := h (false,b.map f) ((mem_fork f).mpr (.inr rfl))
        rw [List.length_map] at hb
        exact ⟨⟨fun e he => h e ((mem_fork f).mpr (.inl (.inl he))),
          fun e he => h e ((mem_fork f).mpr (.inl (.inr he)))⟩,hb⟩
      · rintro ⟨⟨hl,hr⟩,hb⟩ e he
        rcases (mem_fork f).mp he with (a|a) | rfl
        · exact hl e a
        · exact hr e a
        · change (b.map f).length ≤ k
          rw [List.length_map]
          exact hb
    rw [eq,il,ir]
    constructor
    · rintro ⟨⟨hl,hr⟩,hb⟩ (_ | ⟨a,p⟩)
      · exact hb
      cases a
      · exact hl p
      · exact hr p
    · exact fun h => ⟨⟨fun p => h (false :: p),fun p => h (true :: p)⟩,h []⟩

/-- The maximum is measured from the tape, with width zero for an empty bag. -/
theorem width_le (T : BagTree V) (k : ℕ) :
    width (write f T) ≤ k ↔ ∀ p, (T.look p).length ≤ k+1 := by
  have sub (m : ℕ) : m - 1 ≤ k ↔ m ≤ k + 1 := by omega
  rw [← rows_le f T (k+1),width,sub]
  constructor
  · intro h e he
    refine le_trans ?_ h
    exact le_maxList_of_mem (List.mem_map.mpr ⟨e,he,rfl⟩)
  · intro h
    apply maxList_le
    intro j hj
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hj
    exact h e he

theorem write_length {s : Schedule V} {k m : ℕ} (fit : s.Fits k m) :
    (write f s.bags).length = 2*m+1 := by
  induction s generalizing m with
  | tip b =>
    rw [Schedule.Fits] at fit
    rw [fit.2] <;> rfl
  | fork b ls l r il ir =>
    rw [Schedule.Fits] at fit
    obtain ⟨_,i,j,rfl,hi,hj⟩ := fit
    rw [Schedule.bags,write,List.length_append,List.length_append,List.length_singleton,
      il hi,ir hj]
    omega

end HasseJump.Frontier.BagTree
