import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup

/-! A machine on named bit cells. A gate reads two cells and writes a third
through a two-input truth table. A test branches on one cell. A loop repeats
its body while a cell is set. It has no run if its stated bound is used up
while the cell is still set, so a run never depends on the bound. Each gate,
test and loop check costs one step. The cells a command mentions are its
storage and its nodes are its code. -/
namespace ATSPCore.Cells

inductive Cmd (A : Type)
  | nop
  | gate (f : Bool → Bool → Bool) (a b c : A)
  | seq (p q : Cmd A)
  | test (a : A) (p q : Cmd A)
  | loop (k : ℕ) (a : A) (p : Cmd A)

variable {A α : Type}

abbrev Store (A : Type) := A → Bool

section
variable [DecidableEq A]

/-- `Runs p s s' t`: started on store `s`, command `p` stops on `s'` after `t` steps. -/
inductive Runs : Cmd A → Store A → Store A → ℕ → Prop
  | nop (s : Store A) : Runs .nop s s 0
  | gate (f : Bool → Bool → Bool) (a b c : A) (s : Store A) :
      Runs (.gate f a b c) s (Function.update s c (f (s a) (s b))) 1
  | seq {p q : Cmd A} {s s₁ s₂ : Store A} {t u : ℕ} :
      Runs p s s₁ t → Runs q s₁ s₂ u → Runs (.seq p q) s s₂ (t+u)
  | yes {a : A} {p q : Cmd A} {s s' : Store A} {t : ℕ} :
      s a = true → Runs p s s' t → Runs (.test a p q) s s' (t+1)
  | no {a : A} {p q : Cmd A} {s s' : Store A} {t : ℕ} :
      s a = false → Runs q s s' t → Runs (.test a p q) s s' (t+1)
  | exit {k : ℕ} {a : A} {p : Cmd A} {s : Store A} :
      s a = false → Runs (.loop k a p) s s 1
  | step {k : ℕ} {a : A} {p : Cmd A} {s s₁ s₂ : Store A} {t u : ℕ} :
      s a = true → Runs p s s₁ t → Runs (.loop k a p) s₁ s₂ u →
        Runs (.loop (k+1) a p) s s₂ (t+u+1)

/-- The machine is deterministic. -/
theorem Runs.det {p : Cmd A} {s s₁ s₂ : Store A} {t₁ t₂ : ℕ}
    (h₁ : Runs p s s₁ t₁) (h₂ : Runs p s s₂ t₂) : s₁ = s₂ ∧ t₁ = t₂ := by
  induction h₁ generalizing s₂ t₂ with
  | nop => cases h₂; exact ⟨rfl,rfl⟩
  | gate => cases h₂; exact ⟨rfl,rfl⟩
  | seq _ _ ih₁ ih₂ =>
    cases h₂ with
    | seq a b =>
      obtain ⟨rfl,rfl⟩ := ih₁ a
      obtain ⟨rfl,rfl⟩ := ih₂ b
      exact ⟨rfl,rfl⟩
  | yes ha _ ih =>
    cases h₂ with
    | yes _ b => obtain ⟨rfl,rfl⟩ := ih b; exact ⟨rfl,rfl⟩
    | no hb _ => rw [ha] at hb; contradiction
  | no ha _ ih =>
    cases h₂ with
    | yes hb _ => rw [ha] at hb; contradiction
    | no _ b => obtain ⟨rfl,rfl⟩ := ih b; exact ⟨rfl,rfl⟩
  | exit ha =>
    cases h₂ with
    | exit => exact ⟨rfl,rfl⟩
    | step hb _ _ => rw [ha] at hb; contradiction
  | step ha _ _ ih₁ ih₂ =>
    cases h₂ with
    | exit hb => rw [ha] at hb; contradiction
    | step _ a b =>
      obtain ⟨rfl,rfl⟩ := ih₁ a
      obtain ⟨rfl,rfl⟩ := ih₂ b
      exact ⟨rfl,rfl⟩

/-- Cells a command may write. -/
def Cmd.writes : Cmd A → Finset A
  | .nop => ∅
  | .gate _ _ _ c => {c}
  | .seq p q => p.writes ∪ q.writes
  | .test _ p q => p.writes ∪ q.writes
  | .loop _ _ p => p.writes

/-- Cells a command mentions. They bound its storage. -/
def Cmd.cells : Cmd A → Finset A
  | .nop => ∅
  | .gate _ a b c => {a,b,c}
  | .seq p q => p.cells ∪ q.cells
  | .test a p q => insert a (p.cells ∪ q.cells)
  | .loop _ a p => insert a p.cells

/-- Every gate of the command writes a cell satisfying `Q`. -/
def Cmd.Into (Q : A → Prop) : Cmd A → Prop
  | .nop => True
  | .gate _ _ _ c => Q c
  | .seq p q => p.Into Q ∧ q.Into Q
  | .test _ p q => p.Into Q ∧ q.Into Q
  | .loop _ _ p => p.Into Q

theorem Cmd.Into.writes {Q : A → Prop} {p : Cmd A} (h : p.Into Q) : ∀ z ∈ p.writes, Q z := by
  induction p with
  | nop => simp [Cmd.writes]
  | gate f a b c => simpa [Cmd.writes,Cmd.Into] using h
  | seq p q ihp ihq =>
    intro z hz
    rcases Finset.mem_union.mp hz with hz|hz
    · exact ihp h.1 z hz
    exact ihq h.2 z hz
  | test a p q ihp ihq =>
    intro z hz
    rcases Finset.mem_union.mp hz with hz|hz
    · exact ihp h.1 z hz
    exact ihq h.2 z hz
  | loop k a p ih => exact ih h

omit [DecidableEq A] in
lemma Cmd.Into.mono {Q R : A → Prop} {p : Cmd A} (h : p.Into Q) (hr : ∀ z, Q z → R z) :
    p.Into R := by
  induction p with
  | nop => trivial
  | gate f a b c => exact hr _ h
  | seq p q ihp ihq => exact ⟨ihp h.1,ihq h.2⟩
  | test a p q ihp ihq => exact ⟨ihp h.1,ihq h.2⟩
  | loop k a p ih => exact ih h

lemma not_mem_of_into {p : Cmd A} {z : A} (h : p.Into fun w => w ≠ z) : z ∉ p.writes :=
  fun hz => h.writes z hz rfl

/-- A cell that is never written keeps its value. -/
theorem Runs.frame {p : Cmd A} {s s' : Store A} {t : ℕ} (h : Runs p s s' t) {z : A}
    (hz : z ∉ p.writes) : s' z = s z := by
  induction h with
  | nop => rfl
  | gate f a b c s =>
    have : z ≠ c := by simpa [Cmd.writes] using hz
    exact Function.update_of_ne this ..
  | seq _ _ ih₁ ih₂ =>
    simp only [Cmd.writes,Finset.mem_union,not_or] at hz
    rw [ih₂ hz.2,ih₁ hz.1]
  | yes _ _ ih =>
    simp only [Cmd.writes,Finset.mem_union,not_or] at hz
    exact ih hz.1
  | no _ _ ih =>
    simp only [Cmd.writes,Finset.mem_union,not_or] at hz
    exact ih hz.2
  | exit => rfl
  | step _ _ _ ih₁ ih₂ =>
    rw [ih₂ hz,ih₁ hz]

lemma Runs.exit_of {k : ℕ} {a : A} {p : Cmd A} {s : Store A} (h : s a = false) :
    Runs (.loop k a p) s s 1 := .exit h

end

/-- Size of the code. -/
def Cmd.size : Cmd A → ℕ
  | .nop => 1
  | .gate .. => 1
  | .seq p q => p.size+q.size+1
  | .test _ p q => p.size+q.size+1
  | .loop _ _ p => p.size+1

def copy (a c : A) : Cmd A := .gate (fun x _ => x) a a c

def put (v : Bool) (c : A) : Cmd A := .gate (fun _ _ => v) c c c

/-- Run one command per list element, in order. -/
def each (l : List α) (f : α → Cmd A) : Cmd A := l.foldr (fun x p => .seq (f x) p) .nop

@[simp] lemma each_nil (f : α → Cmd A) : each [] f = .nop := rfl

@[simp] lemma each_cons (x : α) (l : List α) (f : α → Cmd A) :
    each (x::l) f = .seq (f x) (each l f) := rfl

@[simp] lemma into_each {Q : A → Prop} {l : List α} {f : α → Cmd A} :
    (each l f).Into Q ↔ ∀ x ∈ l, (f x).Into Q := by
  induction l with
  | nil => simp [Cmd.Into]
  | cons x l ih => simp [Cmd.Into,ih]

@[simp] lemma into_put {Q : A → Prop} {v : Bool} {c : A} : (put v c).Into Q ↔ Q c := Iff.rfl

@[simp] lemma into_copy {Q : A → Prop} {a c : A} : (copy a c).Into Q ↔ Q c := Iff.rfl

lemma size_each (l : List α) (f : α → Cmd A) {k : ℕ} (h : ∀ x ∈ l, (f x).size ≤ k) :
    (each l f).size ≤ l.length*(k+1)+1 := by
  induction l with
  | nil => simp [Cmd.size]
  | cons x l ih =>
    have a := h x (List.mem_cons_self ..)
    have b := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    simp only [each_cons,Cmd.size,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

@[simp] lemma size_each_gate (l : List α) (g : α → Bool → Bool → Bool) (a b c : α → A) :
    (each l fun x => .gate (g x) (a x) (b x) (c x)).size = 2*l.length+1 := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [each_cons,Cmd.size,ih,List.length_cons]; omega

@[simp] lemma size_each_pair (l : List α) (g h : α → Bool → Bool → Bool) (a b c d e f : α → A) :
    (each l fun x => .seq (.gate (g x) (a x) (b x) (c x)) (.gate (h x) (d x) (e x) (f x))).size =
      4*l.length+1 := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [each_cons,Cmd.size,ih,List.length_cons]; omega

/-- Every cell that the command mentions satisfies `Q`. -/
def Cmd.Uses (Q : A → Prop) : Cmd A → Prop
  | .nop => True
  | .gate _ a b c => Q a ∧ Q b ∧ Q c
  | .seq p q => p.Uses Q ∧ q.Uses Q
  | .test a p q => Q a ∧ p.Uses Q ∧ q.Uses Q
  | .loop _ a p => Q a ∧ p.Uses Q

lemma Cmd.Uses.mono {Q R : A → Prop} {p : Cmd A} (h : p.Uses Q) (hr : ∀ z, Q z → R z) :
    p.Uses R := by
  induction p with
  | nop => trivial
  | gate f a b c => exact ⟨hr _ h.1,hr _ h.2.1,hr _ h.2.2⟩
  | seq p q ihp ihq => exact ⟨ihp h.1,ihq h.2⟩
  | test a p q ihp ihq => exact ⟨hr _ h.1,ihp h.2.1,ihq h.2.2⟩
  | loop k a p ih => exact ⟨hr _ h.1,ih h.2⟩

@[simp] lemma uses_each {Q : A → Prop} {l : List α} {f : α → Cmd A} :
    (each l f).Uses Q ↔ ∀ x ∈ l, (f x).Uses Q := by
  induction l with
  | nil => simp [Cmd.Uses]
  | cons x l ih => simp [Cmd.Uses,ih]

section
variable [DecidableEq A]

theorem Cmd.Uses.cells {Q : A → Prop} {p : Cmd A} (h : p.Uses Q) : ∀ z ∈ p.cells, Q z := by
  induction p with
  | nop => simp [Cmd.cells]
  | gate f a b c =>
    intro z hz
    simp only [Cmd.cells,Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl|rfl
    exacts [h.1,h.2.1,h.2.2]
  | seq p q ihp ihq =>
    intro z hz
    rcases Finset.mem_union.mp hz with hz|hz
    · exact ihp h.1 z hz
    exact ihq h.2 z hz
  | test a p q ihp ihq =>
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl|hz
    · exact h.1
    rcases Finset.mem_union.mp hz with hz|hz
    · exact ihp h.2.1 z hz
    exact ihq h.2.2 z hz
  | loop k a p ih =>
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl|hz
    · exact h.1
    exact ih h.2 z hz

/-- A command mentions only its own cells. -/
lemma uses_cells (p : Cmd A) : p.Uses (· ∈ p.cells) := by
  induction p with
  | nop => trivial
  | gate f a b c => simp [Cmd.Uses,Cmd.cells]
  | seq p q ihp ihq =>
    exact ⟨ihp.mono fun _ h => Finset.mem_union_left _ h,ihq.mono fun _ h => Finset.mem_union_right _ h⟩
  | test a p q ihp ihq =>
    exact ⟨Finset.mem_insert_self _ _,
      ihp.mono fun _ h => Finset.mem_insert_of_mem (Finset.mem_union_left _ h),
      ihq.mono fun _ h => Finset.mem_insert_of_mem (Finset.mem_union_right _ h)⟩
  | loop k a p ih => exact ⟨Finset.mem_insert_self _ _,ih.mono fun _ h => Finset.mem_insert_of_mem h⟩

lemma mem_writes_each {l : List α} {f : α → Cmd A} {z : A} :
    z ∈ (each l f).writes ↔ ∃ x ∈ l, z ∈ (f x).writes := by
  induction l with
  | nil => simp [Cmd.writes]
  | cons x l ih => simp [Cmd.writes,ih]

lemma mem_cells_each {l : List α} {f : α → Cmd A} {z : A} :
    z ∈ (each l f).cells ↔ ∃ x ∈ l, z ∈ (f x).cells := by
  induction l with
  | nil => simp [Cmd.cells]
  | cons x l ih => simp [Cmd.cells,ih]

/-- One gate per element. No gate reads a cell written by another, and no two
gates write the same cell. -/
theorem each_gates (l : List α) (g : α → Bool → Bool → Bool) (a b c : α → A)
    (nd : l.Nodup) (sep : ∀ x ∈ l, ∀ y ∈ l, x ≠ y → c x ≠ c y ∧ c x ≠ a y ∧ c x ≠ b y)
    (s : Store A) :
    ∃ s', Runs (each l fun x => .gate (g x) (a x) (b x) (c x)) s s' l.length ∧
      (∀ x ∈ l, s' (c x) = g x (s (a x)) (s (b x))) ∧
      ∀ z, (∀ x ∈ l, c x ≠ z) → s' z = s z := by
  induction l generalizing s with
  | nil => exact ⟨s,.nop s,by simp,fun _ _ => rfl⟩
  | cons x l ih =>
    obtain ⟨nx,nd⟩ := List.nodup_cons.mp nd
    let s₁ := Function.update s (c x) (g x (s (a x)) (s (b x)))
    have sep' : ∀ y ∈ l, ∀ w ∈ l, y ≠ w → c y ≠ c w ∧ c y ≠ a w ∧ c y ≠ b w :=
      fun y hy w hw => sep y (List.mem_cons_of_mem _ hy) w (List.mem_cons_of_mem _ hw)
    obtain ⟨s',run,val,keep⟩ := ih nd sep' s₁
    have far (y : A) (hy : ∀ w ∈ l, c w ≠ y) : s' y = s₁ y := keep y hy
    refine ⟨s',?_,?_,?_⟩
    · have := Runs.seq (Runs.gate (g x) (a x) (b x) (c x) s) run
      simpa [Nat.add_comm] using this
    · intro y hy
      rcases List.mem_cons.mp hy with rfl|hy
      · rw [far _ fun w hw => (sep w (List.mem_cons_of_mem _ hw) y (List.mem_cons_self ..)
            (fun e => nx (e ▸ hw))).1]
        simp [s₁]
      rw [val y hy]
      have ne : y ≠ x := fun e => nx (e ▸ hy)
      have h₁ := (sep x (List.mem_cons_self ..) y (List.mem_cons_of_mem _ hy) ne.symm)
      simp only [s₁]
      rw [Function.update_of_ne h₁.2.1.symm,Function.update_of_ne h₁.2.2.symm]
    · intro z hz
      rw [far z fun w hw => hz w (List.mem_cons_of_mem _ hw)]
      exact Function.update_of_ne (hz x (List.mem_cons_self ..)).symm ..

lemma any_eq_of {l : List α} {p q : α → Bool} (h : ∀ x ∈ l, p x = q x) : l.any p = l.any q := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.any_cons,h x (List.mem_cons_self ..),
      ih fun y hy => h y (List.mem_cons_of_mem _ hy)]

/-- A running disjunction of cells into one accumulator. -/
theorem each_or (l : List α) (acc : A) (src : α → A) (hs : ∀ x ∈ l, src x ≠ acc)
    (s : Store A) :
    ∃ s', Runs (each l fun x => .gate (· || ·) acc (src x) acc) s s' l.length ∧
      s' acc = (s acc || l.any fun x => s (src x)) ∧ ∀ z, z ≠ acc → s' z = s z := by
  induction l generalizing s with
  | nil => exact ⟨s,.nop s,by simp,fun _ _ => rfl⟩
  | cons x l ih =>
    let s₁ := Function.update s acc (s acc || s (src x))
    obtain ⟨s',run,val,keep⟩ := ih (fun y hy => hs y (List.mem_cons_of_mem _ hy)) s₁
    have same (y : α) (hy : y ∈ l) : s₁ (src y) = s (src y) :=
      Function.update_of_ne (hs y (List.mem_cons_of_mem _ hy)) ..
    refine ⟨s',?_,?_,?_⟩
    · have := Runs.seq (Runs.gate (· || ·) acc (src x) acc s) run
      simpa [Nat.add_comm] using this
    · rw [val,List.any_cons,any_eq_of fun y hy => same y hy]
      simp [s₁,Bool.or_assoc]
    · intro z hz
      rw [keep z hz]
      exact Function.update_of_ne hz ..

lemma Runs.cast {p : Cmd A} {s s' : Store A} {t u : ℕ} (h : Runs p s s' t) (e : t = u) :
    Runs p s s' u := e ▸ h

lemma run_put (v : Bool) (c : A) (s : Store A) : Runs (put v c) s (Function.update s c v) 1 :=
  Runs.gate ..

lemma run_copy (a c : A) (s : Store A) : Runs (copy a c) s (Function.update s c (s a)) 1 :=
  Runs.gate ..

/-- Clear the accumulator, then take the disjunction of the source cells. -/
def orInto (acc : A) (l : List α) (src : α → A) : Cmd A :=
  .seq (put false acc) (each l fun x => .gate (· || ·) acc (src x) acc)

theorem run_orInto (acc : A) (l : List α) (src : α → A) (hs : ∀ x ∈ l, src x ≠ acc)
    (s : Store A) :
    ∃ s', Runs (orInto acc l src) s s' (l.length+1) ∧
      s' acc = l.any (fun x => s (src x)) ∧ ∀ z, z ≠ acc → s' z = s z := by
  let s₁ := Function.update s acc false
  obtain ⟨s',run,val,keep⟩ := each_or l acc src hs s₁
  have same (x : α) (hx : x ∈ l) : s₁ (src x) = s (src x) := Function.update_of_ne (hs x hx) ..
  refine ⟨s',((run_put false acc s).seq run).cast (by omega),?_,?_⟩
  · rw [val,any_eq_of same]
    simp [s₁]
  intro z hz
  rw [keep z hz]
  exact Function.update_of_ne hz ..

omit [DecidableEq A] in
@[simp] lemma into_orInto {Q : A → Prop} {acc : A} {l : List α} {src : α → A} :
    (orInto acc l src).Into Q ↔ Q acc := by
  simp only [orInto,Cmd.Into,into_put,into_each]
  exact ⟨fun h => h.1,fun h => ⟨h,fun _ _ => h⟩⟩

lemma mem_writes_orInto {acc : A} {l : List α} {src : α → A} {z : A} :
    z ∈ (orInto acc l src).writes ↔ z = acc := by
  constructor
  · intro h
    simp only [orInto,put,Cmd.writes,Finset.mem_union,Finset.mem_singleton,
      mem_writes_each] at h
    rcases h with h|⟨_,_,h⟩
    · exact h
    simpa [Cmd.writes] using h
  intro h
  simp [orInto,put,Cmd.writes,h]

/-- The value a forward pass assigns to `u`: its mark, unless the initial flag or an
earlier element of the list is marked. -/
def firstMark [DecidableEq α] (P : α → Bool) : List α → Bool → α → Bool
  | [], _, _ => false
  | w::q, seen, u => if u = w then P w && !seen else firstMark P q (seen || P w) u

lemma firstMark_seen [DecidableEq α] (P : α → Bool) (l : List α) (u : α) : firstMark P l true u = false := by
  induction l with
  | nil => rfl
  | cons w q ih => simp [firstMark,ih]

/-- With the marks of a suffix, the pass selects the head of that suffix. -/
lemma firstMark_head [DecidableEq α] (pre l : List α) (nd : (pre ++ l).Nodup) (u : α) :
    firstMark (fun x => decide (x ∈ l)) (pre ++ l) false u = decide (l.head? = some u) := by
  induction pre with
  | nil =>
    cases l with
    | nil => rfl
    | cons h t =>
      simp only [List.nil_append,firstMark]
      by_cases e : u = h
      · subst e
        simp
      simp [e,firstMark_seen,Ne.symm e]
  | cons w pre ih =>
    obtain ⟨nw,nd⟩ := List.nodup_cons.mp nd
    have wl : w ∉ l := fun hw => nw (List.mem_append_right _ hw)
    simp only [List.cons_append,firstMark]
    by_cases e : u = w
    · subst e
      have : l.head? ≠ some u := fun h => wl (List.mem_of_mem_head? h)
      simp [wl,this]
    simp [e,ih nd,wl]

/-- A forward pass that marks the first element whose source cell is set. -/
theorem each_first [DecidableEq α] (l : List α) (P cur : α → A) (seen : A) (nd : l.Nodup)
    (inj : ∀ x y, cur x = cur y → x = y) (hc : ∀ x y, cur x ≠ P y)
    (hs : ∀ x, cur x ≠ seen) (hp : ∀ x, P x ≠ seen) (s : Store A) :
    ∃ s', Runs (each l fun x => .seq (.gate (fun p q => p && !q) (P x) seen (cur x))
        (.gate (· || ·) seen (P x) seen)) s s' (2*l.length) ∧
      s' seen = (s seen || l.any fun x => s (P x)) ∧
      (∀ u ∈ l, s' (cur u) = firstMark (fun x => s (P x)) l (s seen) u) ∧
      ∀ z, z ≠ seen → (∀ x ∈ l, cur x ≠ z) → s' z = s z := by
  induction l generalizing s with
  | nil => exact ⟨s,.nop s,by simp,by simp,fun _ _ _ => rfl⟩
  | cons w q ih =>
    obtain ⟨nw,nd⟩ := List.nodup_cons.mp nd
    let s₁ := Function.update s (cur w) (s (P w) && !s seen)
    let s₂ := Function.update s₁ seen (s₁ seen || s₁ (P w))
    have e₁ : s₁ seen = s seen := Function.update_of_ne (hs w).symm ..
    have e₂ : s₁ (P w) = s (P w) := Function.update_of_ne (hc w w).symm ..
    have keep (x : α) : s₂ (P x) = s (P x) := by
      simp only [s₂,s₁]
      rw [Function.update_of_ne (hp x),Function.update_of_ne (hc w x).symm]
    have pf : (fun x => s₂ (P x)) = fun x => s (P x) := funext keep
    have s2 : s₂ seen = (s seen || s (P w)) := by simp [s₂,e₁,e₂]
    obtain ⟨s',run,sv,cv,fr⟩ := ih nd s₂
    refine ⟨s',(((Runs.gate (fun p q => p && !q) (P w) seen (cur w) s).seq
      (Runs.gate (· || ·) seen (P w) seen s₁)).seq run).cast (by simp; omega),?_,?_,?_⟩
    · rw [sv,pf,s2,List.any_cons,Bool.or_assoc]
    · intro u hu
      by_cases e : u = w
      · subst e
        have far : ∀ x ∈ q, cur x ≠ cur u := fun x hx h => nw (inj x u h ▸ hx)
        rw [fr _ (hs u) far]
        simp [s₂,s₁,firstMark,Function.update_of_ne (hs u)]
      have hq : u ∈ q := (List.mem_cons.mp hu).resolve_left e
      rw [cv u hq,pf,s2]
      simp [firstMark,e]
    intro z hz hx
    rw [fr z hz fun x hx' => hx x (List.mem_cons_of_mem _ hx')]
    simp only [s₂,s₁]
    rw [Function.update_of_ne hz,Function.update_of_ne (hx w (List.mem_cons_self ..)).symm]

end

end ATSPCore.Cells
