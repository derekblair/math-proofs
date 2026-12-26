import MathProofs.ATSPCore.Boolean

/-! Depth-first schedules for a static Boolean controller.

A tick evaluates a two-input truth table into one bit, copies a bit,
or branches on a bit. Wiring, including the order of the input ports,
is static. A register holds one bit. The cost fields are observations,
never inputs to a control decision. -/
namespace ATSPCore.Circuit
open Finset
variable {I O V α β : Type}

structure Run (α : Type) where
  value : α
  ticks : ℕ
  peak : ℕ

/-- The first computation finishes before the second starts. Only
the indicated bits of its state remain live across the call. -/
def Run.seq (a : Run α) (keep : ℕ) (f : α → Run β) : Run β :=
  let r := f a.value
  ⟨r.value,a.ticks+r.ticks,max a.peak (keep+r.peak)⟩

def Run.pre (steps held : ℕ) (r : Run α) : Run α :=
  ⟨r.value,steps+r.ticks,held+r.peak⟩

def issue (x : I → Bool) : List (Instruction I) → Run (List Bool)
  | [] => ⟨[],0,0⟩
  | i::l =>
    let r := issue x l
    ⟨i.run x r.value,r.ticks+1,r.peak+1⟩

theorem issue_exact (x : I → Bool) (l : List (Instruction I)) :
    issue x l = ⟨execute x l,l.length,l.length⟩ := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [issue,ih]; rfl

/-- Evaluate the tape once, then copy the selected output registers. -/
def fire [Fintype O] (c : Net I O) (x : I → Bool) : Run (O → Bool) :=
  let r := issue x c.ops
  let n := Fintype.card O
  ⟨fun o => (c.read o).get x r.value,r.ticks+n,r.peak+n⟩

lemma fire_exact [Fintype O] (c : Net I O) (x : I → Bool) :
    fire c x = ⟨c.run x,c.ops.length+Fintype.card O,c.ops.length+Fintype.card O⟩ := by
  rw [fire,issue_exact]
  rfl

abbrev Mask (V : Type) := V → Bool

/-- Price a streaming OR including initialization. -/
def marked (r : Mask V) : List V → Run Bool
  | [] => ⟨false,1,1⟩
  | v::l =>
    let t := marked r l
    ⟨r v || t.value,t.ticks+1,t.peak⟩

theorem marked_exact (r : Mask V) (l : List V) :
    ((marked r l).value = true ↔ ∃ v ∈ l, r v = true) ∧
    (marked r l).ticks = l.length+1 ∧ (marked r l).peak = 1 := by
  induction l with
  | nil => simp [marked]
  | cons v l ih => simp [marked,ih.1,ih.2.1,ih.2.2]

/-- Read one mask bit, possibly call a child, then test its success
bit. On failure release the child before advancing. The mask and scan
position are held by the caller. -/
def scan (r : Mask V) (f : V → Run (Option α)) : List V → Run (Option α)
  | [] => ⟨none,1,1⟩
  | v::l =>
    if r v then
      let a := f v
      let b := match a.value with
        | none => scan r f l
        | some y => ⟨some y,0,0⟩
      ⟨b.value,a.ticks+2+b.ticks,max a.peak b.peak⟩
    else Run.pre 1 0 (scan r f l)

lemma scan_some {r : Mask V} {f : V → Run (Option α)} {l : List V} {u : α}
    (e : (scan r f l).value = some u) :
    ∃ v ∈ l, r v = true ∧ (f v).value = some u := by
  induction l with
  | nil => contradiction
  | cons v l ih =>
    rw [scan] at e
    split at e
    next hv =>
      cases h : (f v).value with
      | none =>
        obtain ⟨w,hw,g⟩ := ih (by simpa only [h] using e)
        exact ⟨w,List.mem_cons_of_mem _ hw,g⟩
      | some z =>
        exact ⟨v,List.mem_cons_self ..,hv,by simpa only [h] using e⟩
    obtain ⟨w,hw,g⟩ := ih e
    exact ⟨w,List.mem_cons_of_mem _ hw,g⟩

lemma scan_none {r : Mask V} {f : V → Run (Option α)} {l : List V}
    (e : (scan r f l).value = none) : ∀ v ∈ l, r v = true → (f v).value = none := by
  induction l with
  | nil => simp
  | cons v l ih =>
    rw [scan] at e
    split at e
    next hv =>
      cases h : (f v).value with
      | none =>
        have a := ih (by simpa only [h] using e)
        intro w hw
        rcases List.mem_cons.mp hw with rfl|hw
        · exact fun _ => h
        exact a w hw
      | some => simp [h] at e
    next hv =>
      intro w hw
      rcases List.mem_cons.mp hw with rfl|hw
      · exact fun p => (hv p).elim
      exact ih e w hw

theorem scan_bill (r : Mask V) (f : V → Run (Option α)) (l : List V) {t s : ℕ}
    (hs : 1 ≤ s) (h : ∀ v, r v = true → (f v).ticks ≤ t ∧ (f v).peak ≤ s) :
    (scan r f l).ticks ≤ 2*l.length+1+(l.filter r).length*t ∧ (scan r f l).peak ≤ s := by
  induction l with
  | nil => simp [scan,hs]
  | cons v l ih =>
    rw [scan,List.filter_cons,List.length_cons]
    by_cases hv : r v = true
    · have a := h v hv
      simp only [hv,ite_true,List.length_cons,Nat.succ_mul]
      cases (f v).value <;> simp only <;> constructor <;> omega
    simp [hv,Run.pre]
    constructor <;> omega

end ATSPCore.Circuit
