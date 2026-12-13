import MathProofs.CompressedJump.Basic

/-! # Flat powers and a verifier independent of expanded length -/

namespace CompressedJump
variable {α : Type*}

abbrev Code (α : Type*) := List (List α × Nat)

/-- Denotational semantics only. A zero power or empty base is harmless. -/
def copies (w : List α) : Nat → List α
  | 0 => []
  | n+1 => copies w n ++ w

def decode (c : Code α) := c.flatMap fun f => copies f.1 f.2

def Narrow (b : Nat) (c : Code α) : Prop := ∀ f ∈ c, f.1.length ≤ b

@[simp] theorem decode_nil : decode ([] : Code α) = [] := rfl
@[simp] theorem decode_cons (w : List α) (n : Nat) (c : Code α) :
    decode ((w,n) :: c) = copies w n ++ decode c := rfl
@[simp] theorem decode_append (c d : Code α) :
    decode (c ++ d) = decode c ++ decode d := List.flatMap_append

@[simp] theorem narrow_cons {b : Nat} {w : List α} {n : Nat} {c : Code α} :
    Narrow b ((w,n) :: c) ↔ w.length ≤ b ∧ Narrow b c := by simp [Narrow]

theorem narrow_append {c d : Code α} {b : Nat} (h : Narrow b c) (g : Narrow b d) :
    Narrow b (c ++ d) := by
  intro f hf
  exact (List.mem_append.mp hf).elim (h f) (g f)

@[simp] theorem copies_length (w : List α) (n : Nat) : (copies w n).length = n * w.length := by
  induction n with
  | zero => simp [copies]
  | succ n ih => simp [copies, ih, Nat.succ_mul]

theorem copies_add (w : List α) (m n : Nat) : copies w (m+n) = copies w m ++ copies w n := by
  induction n with
  | zero => simp [copies]
  | succ n ih => simp [copies, ih]

theorem copies_front (w : List α) (n : Nat) : copies w (n+1) = w ++ copies w n := by
  rw [Nat.add_comm, copies_add]; simp [copies]

@[simp] theorem copies_mem {x : α} {w : List α} {n : Nat} :
    x ∈ copies w (n+1) ↔ x ∈ w := by
  induction n with
  | zero => simp [copies]
  | succ n ih => rw [copies, List.mem_append, ih, or_self]

/-- Capping every exponent at two preserves all ordered type pairs, even
when the two occurrences come from different copies of the same base. -/
def skeleton (c : Code α) : List α :=
  c.flatMap fun f => copies f.1 (min f.2 2)

theorem mem_cap {w : List α} {x : α} (n : Nat) :
    x ∈ copies w (min n 2) ↔ x ∈ copies w n := by
  cases n with
  | zero => rfl
  | succ n =>
    cases n with
    | zero => rfl
    | succ n =>
      rw [show min (n+1+1) 2 = 2 by omega, copies_mem, copies_mem]

theorem mem_skeleton {x : α} {c : Code α} : x ∈ skeleton c ↔ x ∈ decode c := by
  simp only [skeleton, decode, List.mem_flatMap, mem_cap]

theorem legal_cap [PartialOrder α] (w : List α) (n : Nat) :
    Legal (copies w (min n 2)) ↔ Legal (copies w n) := by
  cases n with
  | zero => rfl
  | succ n =>
    cases n with
    | zero => rfl
    | succ n =>
      rw [show min (n+1+1) 2 = 2 by omega]
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [show copies w (n+1+1+1) = copies w (n+1+1) ++ w by rfl, legal_append, ← ih]
        simp only [copies_mem]
        refine ⟨fun h => ⟨h, ?_⟩, fun h => h.1⟩
        rw [copies, legal_append] at h
        simpa only [copies_mem] using h.2

theorem skeleton_legal [PartialOrder α] (c : Code α) :
    Legal (skeleton c) ↔ Legal (decode c) := by
  induction c with
  | nil => rfl
  | cons f c ih =>
    change Legal (copies f.1 (min f.2 2) ++ skeleton c) ↔ Legal (copies f.1 f.2 ++ decode c)
    simp only [legal_append, legal_cap, ih, mem_cap, mem_skeleton]

def tally [DecidableEq α] (x : α) : Code α → Nat
  | [] => 0
  | (w,n) :: c => n * w.count x + tally x c

theorem copies_count [DecidableEq α] (x : α) (w : List α) (n : Nat) :
    (copies w n).count x = n * w.count x := by
  induction n with
  | zero => simp [copies]
  | succ n ih => simp [copies, ih, Nat.succ_mul]

theorem tally_eq [DecidableEq α] (x : α) (c : Code α) : tally x c = (decode c).count x := by
  induction c with
  | nil => rfl
  | cons f c ih => obtain ⟨w,n⟩ := f; simp [tally, ih, copies_count]

/-- A cut inside one power leaves whole copies and at most one partial word. -/
theorem split_copies (w : List α) (n : Nat) {u v : List α} (h : copies w n = u ++ v) :
    ∃ (k : Nat) (a : List α), a.length ≤ w.length ∧ copies w k ++ a = u := by
  induction n generalizing u v with
  | zero =>
    have he : u = [] := (List.append_eq_nil_iff.mp h.symm).1
    exact ⟨0, [], by simp, he.symm⟩
  | succ n ih =>
    rw [copies] at h
    rcases List.append_eq_append_iff.mp h with ⟨a, ha, hw⟩ | ⟨b, hb, _⟩
    · exact ⟨n, a, by rw [hw, List.length_append]; omega, ha.symm⟩
    · exact ih hb

theorem split_code (c : Code α) {b : Nat} (hc : Narrow b c) {u v : List α}
    (h : decode c = u ++ v) :
    ∃ d : Code α, Narrow b d ∧ d.length ≤ c.length + 1 ∧ decode d = u := by
  induction c generalizing u v with
  | nil =>
    have he : u = [] := (List.append_eq_nil_iff.mp h.symm).1
    exact ⟨[], by simp [Narrow], by simp, he.symm⟩
  | cons f c ih =>
    obtain ⟨w, n⟩ := f
    obtain ⟨hw, hc⟩ := narrow_cons.mp hc
    rw [decode_cons] at h
    rcases List.append_eq_append_iff.mp h with ⟨a, ha, hd⟩ | ⟨a, ha, _⟩
    · obtain ⟨d, hb, hl, he⟩ := ih hc hd
      exact ⟨(w,n) :: d, narrow_cons.mpr ⟨hw, hb⟩, by simp; omega, by rw [decode_cons, he, ha]⟩
    · obtain ⟨k, s, hs, he⟩ := split_copies w n ha
      refine ⟨[(w,k),(s,1)], ?_, by simp, ?_⟩
      · exact narrow_cons.mpr ⟨hw, narrow_cons.mpr ⟨hs.trans hw, by simp [Narrow]⟩⟩
      · simpa [copies] using he

variable [PartialOrder α] [DecidableLE α]

omit [PartialOrder α] [DecidableLE α] in
theorem last_copies (p : Option α) (w : List α) (n : Nat) :
    last p (copies w (n+1)) = last p w := by
  rw [copies, last_append]
  cases w with
  | nil =>
    have e : copies ([] : List α) n = [] := List.eq_nil_of_length_eq_zero (by simp)
    rw [e]; rfl
  | cons => rfl

theorem score_copies (p : Option α) (w : List α) (n : Nat) :
    score p (copies w (n+1)) = score p w + n * score (last p w) w := by
  induction n with
  | zero => simp [copies]
  | succ n ih =>
    rw [copies, score_append, last_copies, ih, Nat.succ_mul, Nat.add_assoc]

/-- Both calls to score read just one base word. -/
def scan (p : Option α) : Code α → Nat
  | [] => 0
  | (_,0) :: c => scan p c
  | (w,n+1) :: c =>
    score p w + n * score (last p w) w + scan (last p w) c

theorem scan_eq (c : Code α) (p : Option α) : scan p c = score p (decode c) := by
  induction c generalizing p with
  | nil => rfl
  | cons f c ih =>
    obtain ⟨w,n⟩ := f
    cases n with
    | zero => exact ih p
    | succ n => rw [scan, decode_cons, score_append, score_copies, last_copies, ih]

variable [DecidableEq α] [DecidableLT α]

/-- The caller supplies the finite type list. No expanded word is evaluated. -/
def verify (types : List α) (L : α → Nat) (t : Nat) (c : Code α) : Bool :=
  decide ((skeleton c).Pairwise (fun a b => ¬ b < a)) &&
  types.all (fun x => tally x c == L x) && (scan none c == t)

theorem verify_iff (types : List α) (all : ∀ x, x ∈ types)
    (L : α → Nat) (t : Nat) (c : Code α) :
    verify types L t c = true ↔ Fits L (decode c) ∧ jumps (decode c) = t := by
  simp only [verify, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq,
    tally_eq, scan_eq]
  change (Legal (skeleton c) ∧ _) ∧ _ ↔ _
  rw [skeleton_legal]
  exact ⟨fun h => ⟨⟨h.1.1, fun x => h.1.2 x (all x)⟩, h.2⟩,
    fun h => ⟨⟨h.1.1, fun x _ => h.1.2 x⟩, h.2⟩⟩

end CompressedJump
