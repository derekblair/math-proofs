import MathProofs.ATSPCore.CellNet
import MathProofs.ATSPCore.RecognizeBits

/-! The depth-first search of `traverse` on cells. Each depth owns a static
frame: the retained set, the engine's answer, the labels still to scan, a one-hot
cursor, a conjunction row and four flags. The instruction registers, the success
flag and the returned set are shared. A scan step selects the first pending label,
so the child program occurs once, inside the loop, and the code grows linearly
with the depth. Every tick of the schedule costs at most `7n+7` machine steps. -/
noncomputable section
namespace ATSPCore.Cells
open Finset Circuit
open scoped Classical

/-- The cells of the search. -/
inductive Slot (X V : Type)
  | zero
  | input (x : X)
  | tape (t : ℕ)
  | found
  | result (v : V)
  | mask (j : ℕ) (v : V)
  | out (j : ℕ) (v : V)
  | wait (j : ℕ) (v : V)
  | cur (j : ℕ) (v : V)
  | both (j : ℕ) (v : V)
  | bad (j : ℕ)
  | seen (j : ℕ)
  | hit (j : ℕ)
  | go (j : ℕ)

variable {X V I : Type} {b : ℕ} [Fintype V]

local notation "n₀" => Fintype.card V

section Program
variable (o : Emit.Order V) (c : Net (X ⊕ V) V)

/-- Operand cells at depth `j`: the data and the retained set of that depth. -/
def operand (j : ℕ) : X ⊕ V → Slot X V := Sum.elim .input (.mask j)

/-- Run the engine on the data and the retained set of depth `j`. -/
def fireAt (j : ℕ) : Cmd (Slot X V) := netCmd .zero (operand j) .tape c o.items (.out j)

/-- Raise the success flag and copy out the retained set. -/
def reportAt (j : ℕ) : Cmd (Slot X V) :=
  .seq (put true .found) (each o.items fun v => copy (.mask j v) (.result v))

/-- Continue while a label is pending and nothing has been found. -/
def goAt (j : ℕ) : Cmd (Slot X V) :=
  .seq (orInto (.go j) o.items (.wait j)) (.gate (fun g f => g && !f) (.go j) .found (.go j))

/-- Mark the first pending label in the cursor. -/
def pickAt (j : ℕ) : Cmd (Slot X V) :=
  .seq (put false (.seen j)) (each o.items fun v =>
    .seq (.gate (fun p q => p && !q) (.wait j v) (.seen j) (.cur j v))
      (.gate (· || ·) (.seen j) (.wait j v) (.seen j)))

/-- Test the cursor against the answer and retire it. On a hit, search below the
retained set without the cursor label. -/
def stepAt (j : ℕ) (child : Cmd (Slot X V)) : Cmd (Slot X V) :=
  .seq (pickAt o (j+1))
  (.seq (each o.items fun v => .gate (· && ·) (.cur (j+1) v) (.out (j+1) v) (.both (j+1) v))
  (.seq (orInto (.hit (j+1)) o.items (.both (j+1)))
  (.seq (each o.items fun v =>
      .gate (fun p q => p && !q) (.wait (j+1) v) (.cur (j+1) v) (.wait (j+1) v))
  (.seq (.test (.hit (j+1))
      (.seq (each o.items fun v =>
        .gate (fun p q => p && !q) (.mask (j+1) v) (.cur (j+1) v) (.mask j v)) child) .nop)
    (goAt o (j+1))))))

/-- The scan at depth `j+1`. -/
def scanAt (j : ℕ) (child : Cmd (Slot X V)) : Cmd (Slot X V) :=
  .seq (each o.items fun v => put true (.wait (j+1) v))
    (.seq (goAt o (j+1)) (.loop o.items.length (.go (j+1)) (stepAt o j child)))

/-- A node: evaluate the engine, test its answer, then continue or report. -/
def nodeAt (j : ℕ) (next : Cmd (Slot X V)) : Cmd (Slot X V) :=
  .seq (fireAt o c j)
    (.seq (orInto (.bad j) o.items (.out j)) (.test (.bad j) next (reportAt o j)))

/-- The search at depth `j`. -/
def levelAt : ℕ → Cmd (Slot X V)
  | 0 => nodeAt o c 0 .nop
  | j+1 => nodeAt o c (j+1) (scanAt o j (levelAt j))

/-- Clear the flag, retain every label and search to depth `d`. -/
def searchCmd (d : ℕ) : Cmd (Slot X V) :=
  .seq (put false .found) (.seq (each o.items fun v => put true (.mask d v)) (levelAt o c d))

end Program

/-- Cells that the search at depth `j` may change. -/
def Scratch (j : ℕ) : Slot X V → Prop
  | .zero | .input _ => False
  | .tape _ | .found | .result _ => True
  | .mask k _ => k < j
  | .out k _ | .wait k _ | .cur k _ | .both k _ | .bad k | .seen k | .hit k | .go k => k ≤ j

omit [Fintype V] in
lemma scratch_succ {j : ℕ} {z : Slot X V} (h : Scratch j z) : Scratch (j+1) z := by
  cases z <;> simp only [Scratch] at h ⊢ <;> omega

theorem level_into (o : Emit.Order V) (c : Net (X ⊕ V) V) :
    ∀ j, (levelAt o c j).Into (Scratch j)
  | 0 => by
    have hf : (fireAt o c 0).Into (Scratch 0) :=
      into_net (fun _ => trivial) fun _ => Nat.le_refl _
    simp [levelAt,nodeAt,hf,reportAt,Cmd.Into,Scratch]
  | j+1 => by
    have hf : (fireAt o c (j+1)).Into (Scratch (j+1)) :=
      into_net (fun _ => trivial) fun _ => Nat.le_refl _
    have ih : (levelAt o c j).Into (Scratch (j+1)) :=
      (level_into o c j).mono fun _ => scratch_succ
    simp [levelAt,nodeAt,hf,reportAt,scanAt,stepAt,pickAt,goAt,Cmd.Into,Scratch,ih]

/-- The success flag and the returned set encode an optional mask. -/
def Reports (s : Store (Slot X V)) : Option (Mask V) → Prop
  | none => s .found = false
  | some u => s .found = true ∧ ∀ v, s (.result v) = u v

omit [Fintype V] in
lemma Reports.of_eq {s s' : Store (Slot X V)} {r : Option (Mask V)} (h : Reports s r)
    (hf : s' .found = s .found) (hr : ∀ v, s' (.result v) = s (.result v)) : Reports s' r := by
  cases r with
  | none => exact hf.trans h
  | some u => exact ⟨hf.trans h.1,fun v => (hr v).trans (h.2 v)⟩

/-- The decoded answer of a final store. -/
def answer (s : Store (Slot X V)) : Option (Mask V) :=
  if s .found then some fun v => s (.result v) else none

omit [Fintype V] in
lemma answer_of {s : Store (Slot X V)} {r : Option (Mask V)} (h : Reports s r) :
    answer s = r := by
  cases r with
  | none => simp [answer,show s .found = false from h]
  | some u =>
    rw [answer,ite_eq_left h.1]
    exact congrArg some (funext h.2)

/-- The data cells hold `x` and the zero and success cells are clear. -/
structure Ready (x : X → Bool) (s : Store (Slot X V)) : Prop where
  zero : s .zero = false
  input : ∀ i, s (.input i) = x i
  found : s .found = false

lemma any_mem (o : Emit.Order V) (l : List V) :
    (o.items.any fun u => decide (u ∈ l)) = decide (l ≠ []) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true,decide_eq_true_eq,ne_eq]
  constructor
  · rintro ⟨u,_,hu⟩ rfl
    simp at hu
  intro hl
  obtain ⟨w,t,rfl⟩ := List.exists_cons_of_ne_nil hl
  exact ⟨w,o.full w,List.mem_cons_self ..⟩

omit [Fintype V] in
lemma any_onehot (l : List V) {v : V} (hv : v ∈ l) (B : Mask V) :
    (l.any fun u => decide (u = v) && B u) = B v := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨u,_,rfl,h⟩
    exact h
  exact fun h => ⟨v,hv,rfl,h⟩

section Simulation
variable (o : Emit.Order V) {c : Net (X ⊕ V) V} {x : X → Bool}

lemma run_go (j : ℕ) (l : List V) (s : Store (Slot X V))
    (hw : ∀ u, s (.wait j u) = decide (u ∈ l)) :
    ∃ s', Runs (goAt o j) s s' (n₀+2) ∧
      s' (.go j) = (decide (l ≠ []) && !s .found) ∧ ∀ z, z ≠ .go j → s' z = s z := by
  obtain ⟨s₁,r₁,v₁,k₁⟩ := run_orInto (.go j) o.items (.wait j) (fun _ _ => by simp) s
  refine ⟨Function.update s₁ (.go j) (s₁ (.go j) && !s₁ .found),
    (r₁.seq (Runs.gate _ _ _ _ s₁)).cast (by have := o.count; omega),?_,?_⟩
  · rw [Function.update_self,v₁,k₁ .found (by simp),
      show (fun u => s (.wait j u)) = fun u => decide (u ∈ l) from funext hw,any_mem]
  intro z hz
  rw [Function.update_of_ne hz,k₁ z hz]

/-- The value and ticks of one node of the schedule. -/
lemma node_eval (c : Net (X ⊕ V) V) (x : X → Bool) (m : Mask V)
    (g : Mask V → Run (Option (Mask V))) {B : Mask V} (hB : c.run (Sum.elim x m) = B) :
    (node c x m g).value = (if o.items.any B then (g B).value else some m) ∧
    (node c x m g).ticks = c.ops.length + 3*n₀ + 1 +
      (if o.items.any B then 1 + (g B).ticks else n₀ + 2) := by
  have mk := marked_exact B (univ : Finset V).toList
  rw [length_toList,card_univ] at mk
  have e : (checkMask B).value = o.items.any B := by
    apply Bool.eq_iff_iff.mpr
    rw [checkMask,mk.1,List.any_eq_true]
    exact ⟨fun ⟨v,_,h⟩ => ⟨v,o.full v,h⟩,fun ⟨v,_,h⟩ => ⟨v,mem_toList.mpr (mem_univ v),h⟩⟩
  have t : (checkMask B).ticks = n₀ + 1 := mk.2.1
  unfold node
  rw [fire_exact]
  simp only [Run.seq,Run.pre,hB]
  rw [e,t]
  cases o.items.any B <;> simp <;> omega

/-- The search program simulates the schedule at depth `j`. -/
def Simulates (o : Emit.Order V) (c : Net (X ⊕ V) V) (x : X → Bool) (j : ℕ)
    (p : Cmd (Slot X V)) : Prop :=
  ∀ s, Ready x s → ∃ s' t, Runs p s s' t ∧
    Reports s' (traverse o c x j fun v => s (.mask j v)).value ∧
    t ≤ (7*n₀+7) * (traverse o c x j fun v => s (.mask j v)).ticks

/-- One scan step for the label `v` at the head of the pending list. -/
lemma step_sim {j : ℕ} (hc : Simulates o c x j (levelAt o c j)) {m B : Mask V}
    {pre rest : List V} {v : V} (hl : pre ++ v :: rest = o.items)
    {s : Store (Slot X V)} (h : Ready x s)
    (hm : ∀ u, s (.mask (j+1) u) = m u) (hB : ∀ u, s (.out (j+1) u) = B u)
    (hw : ∀ u, s (.wait (j+1) u) = decide (u ∈ v :: rest)) :
    ∃ s' t, Runs (stepAt o j (levelAt o c j)) s s' t ∧
      s' .zero = false ∧ (∀ i, s' (.input i) = x i) ∧
      (∀ u, s' (.mask (j+1) u) = m u) ∧ (∀ u, s' (.out (j+1) u) = B u) ∧
      (∀ u, s' (.wait (j+1) u) = decide (u ∈ rest)) ∧
      s' (.go (j+1)) = (decide (rest ≠ []) && !s' .found) ∧
      if B v = true then Reports s' (traverse o c x j (drop m v)).value ∧
        t ≤ 7*n₀+5 + (7*n₀+7) * (traverse o c x j (drop m v)).ticks
      else s' .found = false ∧ t ≤ 6*n₀+5 := by
  have nd : o.items.Nodup := o.nodup
  have cnt : o.items.length = n₀ := o.count
  have nd' : (pre ++ v :: rest).Nodup := hl ▸ nd
  have vr : v ∉ rest := (List.nodup_cons.mp (List.nodup_append.mp nd').2.1).1
  -- select the first pending label
  obtain ⟨s₁,r₁,-,cur₁,k₁⟩ := each_first o.items (.wait (j+1)) (.cur (j+1)) (.seen (j+1)) nd
    (fun _ _ e => (Slot.cur.inj e).2) (by simp) (by simp) (by simp)
    (Function.update s (.seen (j+1)) false)
  have rp : Runs (pickAt o (j+1)) s s₁ (1+2*o.items.length) := (run_put false _ s).seq r₁
  have hcur (u : V) : s₁ (.cur (j+1) u) = decide (u = v) := by
    rw [cur₁ u (o.full u)]
    have e : (fun y => Function.update s (.seen (j+1)) false (.wait (j+1) y)) =
        fun y => decide (y ∈ v :: rest) := by
      funext y
      rw [Function.update_of_ne (show Slot.wait (j+1) y ≠ Slot.seen (j+1) by simp),hw]
    rw [e,Function.update_self,← hl,firstMark_head pre (v :: rest) nd' u]
    rcases eq_or_ne u v with rfl|ne
    · simp
    simp [ne,Ne.symm ne]
  have keep₁ (z : Slot X V) (h₁ : z ≠ .seen (j+1)) (h₂ : ∀ u, z ≠ .cur (j+1) u) :
      s₁ z = s z := by
    rw [k₁ z h₁ fun u _ => (h₂ u).symm,Function.update_of_ne h₁]
  -- conjunction with the answer and its disjunction
  obtain ⟨s₂,r₂,both₂,k₂⟩ := each_gates o.items (fun _ => (· && ·)) (.cur (j+1)) (.out (j+1))
    (.both (j+1)) nd (fun _ _ _ _ ne => ⟨by simp [ne],by simp,by simp⟩) s₁
  have keep₂ (z : Slot X V) (h₃ : ∀ u, z ≠ .both (j+1) u) : s₂ z = s₁ z :=
    k₂ z fun u _ => (h₃ u).symm
  obtain ⟨s₃,r₃,hit₃,k₃⟩ := run_orInto (.hit (j+1)) o.items (.both (j+1)) (fun _ _ => by simp) s₂
  have hit : s₃ (.hit (j+1)) = B v := by
    rw [hit₃]
    have e : (fun u => s₂ (.both (j+1) u)) = fun u => decide (u = v) && B u := by
      funext u
      rw [both₂ u (o.full u),hcur,keep₁ (.out (j+1) u) (by simp) (by simp),hB]
    rw [e,any_onehot _ (o.full v)]
  -- retire the label
  obtain ⟨s₄,r₄,wait₄,k₄⟩ := each_gates o.items (fun _ p q => p && !q) (.wait (j+1))
    (.cur (j+1)) (.wait (j+1)) nd (fun _ _ _ _ ne => ⟨by simp [ne],by simp [ne],by simp⟩) s₃
  have keep₄ (z : Slot X V) (h₄ : ∀ u, z ≠ .wait (j+1) u) : s₄ z = s₃ z :=
    k₄ z fun u _ => (h₄ u).symm
  have early (z : Slot X V) (h₁ : z ≠ .seen (j+1)) (h₂ : ∀ u, z ≠ .cur (j+1) u)
      (h₃ : ∀ u, z ≠ .both (j+1) u) (h₅ : z ≠ .hit (j+1)) (h₄ : ∀ u, z ≠ .wait (j+1) u) :
      s₄ z = s z := by
    rw [keep₄ z h₄,k₃ z h₅,keep₂ z h₃,keep₁ z h₁ h₂]
  have hw₄ (u : V) : s₄ (.wait (j+1) u) = decide (u ∈ rest) := by
    rw [wait₄ u (o.full u),k₃ (.wait (j+1) u) (by simp),k₃ (.cur (j+1) u) (by simp),
      keep₂ (.wait (j+1) u) (by simp),keep₂ (.cur (j+1) u) (by simp),hcur,
      keep₁ (.wait (j+1) u) (by simp) (by simp),hw]
    rcases eq_or_ne u v with rfl|ne
    · simp [vr]
    simp [ne]
  have z₄ : s₄ .zero = false :=
    (early _ (by simp) (by simp) (by simp) (by simp) (by simp)).trans h.zero
  have i₄ (i : X) : s₄ (.input i) = x i :=
    (early _ (by simp) (by simp) (by simp) (by simp) (by simp)).trans (h.input i)
  have f₄ : s₄ .found = false :=
    (early _ (by simp) (by simp) (by simp) (by simp) (by simp)).trans h.found
  have m₄ (u : V) : s₄ (.mask (j+1) u) = m u :=
    (early _ (by simp) (by simp) (by simp) (by simp) (by simp)).trans (hm u)
  have o₄ (u : V) : s₄ (.out (j+1) u) = B u :=
    (early _ (by simp) (by simp) (by simp) (by simp) (by simp)).trans (hB u)
  have c₄ (u : V) : s₄ (.cur (j+1) u) = decide (u = v) := by
    rw [keep₄ (.cur (j+1) u) (by simp),k₃ (.cur (j+1) u) (by simp),
      keep₂ (.cur (j+1) u) (by simp),hcur]
  have h₄ : s₄ (.hit (j+1)) = B v := by rw [keep₄ (.hit (j+1)) (by simp),hit]
  -- the cells that the child leaves alone
  have child_keep (z : Slot X V) (hz : ¬ Scratch j z) {p q : Store _} {t : ℕ}
      (r : Runs (levelAt o c j) p q t) : q z = p z :=
    r.frame fun hz' => hz ((level_into o c j).writes z hz')
  by_cases hv : B v = true
  · -- search below the retained set without `v`
    obtain ⟨s₅,r₅,mask₅,k₅⟩ := each_gates o.items (fun _ p q => p && !q) (.mask (j+1))
      (.cur (j+1)) (.mask j) nd (fun _ _ _ _ ne => ⟨by simp [ne],by simp,by simp⟩) s₄
    have keep₅ (z : Slot X V) (hz : ∀ u, z ≠ .mask j u) : s₅ z = s₄ z :=
      k₅ z fun u _ => (hz u).symm
    have ready : Ready x s₅ :=
      ⟨(keep₅ _ (by simp)).trans z₄,fun i => (keep₅ _ (by simp)).trans (i₄ i),
        (keep₅ _ (by simp)).trans f₄⟩
    have dm : (fun u => s₅ (.mask j u)) = drop m v := by
      funext u
      rw [mask₅ u (o.full u),m₄,c₄]
      by_cases e : u = v <;> simp [drop,e]
    obtain ⟨s₆,t₆,r₆,rep₆,le₆⟩ := hc s₅ ready
    rw [dm] at rep₆ le₆
    have k₆ (z : Slot X V) (hz : ¬ Scratch j z) (hz' : ∀ u, z ≠ .mask j u) :
        s₆ z = s₄ z := (child_keep z hz r₆).trans (keep₅ z hz')
    obtain ⟨s₇,r₇,go₇,k₇⟩ := run_go o (j+1) rest s₆ fun u => by
      rw [k₆ (.wait (j+1) u) (by simp [Scratch]) (by simp),hw₄]
    have run : Runs (stepAt o j (levelAt o c j)) s s₇
        ((1+2*o.items.length) + (o.items.length + ((o.items.length+1) +
          (o.items.length + ((o.items.length + t₆ + 1) + (n₀+2)))))) :=
      rp.seq (r₂.seq (r₃.seq (r₄.seq ((Runs.yes (by rw [h₄,hv]) (r₅.seq r₆)).seq r₇))))
    refine ⟨s₇,_,run,?_,?_,?_,?_,?_,?_,?_⟩
    · rw [k₇ .zero (by simp),k₆ .zero (by simp [Scratch]) (by simp),z₄]
    · intro i
      rw [k₇ (.input i) (by simp),k₆ (.input i) (by simp [Scratch]) (by simp),i₄]
    · intro u
      rw [k₇ (.mask (j+1) u) (by simp),k₆ (.mask (j+1) u) (by simp [Scratch]) (by simp),m₄]
    · intro u
      rw [k₇ (.out (j+1) u) (by simp),k₆ (.out (j+1) u) (by simp [Scratch]) (by simp),o₄]
    · intro u
      rw [k₇ (.wait (j+1) u) (by simp),k₆ (.wait (j+1) u) (by simp [Scratch]) (by simp),hw₄]
    · rw [go₇,k₇ .found (by simp)]
    rw [ite_eq_left hv]
    refine ⟨rep₆.of_eq (k₇ .found (by simp)) fun u => k₇ (.result u) (by simp),?_⟩
    linarith
  · have hv' : B v = false := by simpa using hv
    obtain ⟨s₇,r₇,go₇,k₇⟩ := run_go o (j+1) rest s₄ hw₄
    have run : Runs (stepAt o j (levelAt o c j)) s s₇
        ((1+2*o.items.length) + (o.items.length + ((o.items.length+1) +
          (o.items.length + ((0 + 1) + (n₀+2)))))) :=
      rp.seq (r₂.seq (r₃.seq (r₄.seq ((Runs.no (by rw [h₄,hv']) (.nop s₄)).seq r₇))))
    refine ⟨s₇,_,run,?_,?_,?_,?_,?_,?_,?_⟩
    · rw [k₇ .zero (by simp),z₄]
    · intro i
      rw [k₇ (.input i) (by simp),i₄]
    · intro u
      rw [k₇ (.mask (j+1) u) (by simp),m₄]
    · intro u
      rw [k₇ (.out (j+1) u) (by simp),o₄]
    · intro u
      rw [k₇ (.wait (j+1) u) (by simp),hw₄]
    · rw [go₇,k₇ .found (by simp)]
    rw [ite_eq_right hv]
    exact ⟨(k₇ .found (by simp)).trans f₄,by omega⟩

/-- The scan loop follows `scan` over the pending suffix `l`. -/
lemma scan_sim {j : ℕ} (hc : Simulates o c x j (levelAt o c j)) (m B : Mask V) :
    ∀ (l pre : List V), pre ++ l = o.items → ∀ k, l.length ≤ k →
      ∀ s : Store (Slot X V), Ready x s →
      (∀ u, s (.mask (j+1) u) = m u) → (∀ u, s (.out (j+1) u) = B u) →
      (∀ u, s (.wait (j+1) u) = decide (u ∈ l)) → s (.go (j+1)) = decide (l ≠ []) →
      ∃ s' t, Runs (.loop k (.go (j+1)) (stepAt o j (levelAt o c j))) s s' t ∧
        Reports s' (scan B (fun v => traverse o c x j (drop m v)) l).value ∧
        t ≤ (7*n₀+7) * (scan B (fun v => traverse o c x j (drop m v)) l).ticks := by
  intro l
  induction l with
  | nil =>
    intro pre _ k _ s h _ _ _ hg
    refine ⟨s,1,.exit (by simpa using hg),h.found,?_⟩
    simp only [scan]
    omega
  | cons v rest ih =>
    intro pre hl k hk s h hm hB hw hg
    obtain ⟨k,rfl⟩ : ∃ k', k = k' + 1 := ⟨k-1,by simp at hk; omega⟩
    have go : s (.go (j+1)) = true := by simpa using hg
    obtain ⟨s₁,t₁,r₁,z₁,i₁,m₁,b₁,w₁,g₁,res⟩ := step_sim o hc hl h hm hB hw
    have hl' : (pre ++ [v]) ++ rest = o.items := by simpa using hl
    have k' : rest.length ≤ k := by simp at hk; omega
    set f := fun v => traverse o c x j (drop m v) with hf
    set K := 7*n₀+7 with hK
    by_cases hv : B v = true
    · rw [ite_eq_left hv] at res
      obtain ⟨rep,le₁⟩ := res
      cases e : (traverse o c x j (drop m v)).value with
      | none =>
        rw [e] at rep
        have f₁ : s₁ .found = false := rep
        obtain ⟨s',t',r',rep',le'⟩ := ih (pre ++ [v]) hl' k k' s₁ ⟨z₁,i₁,f₁⟩ m₁ b₁ w₁
          (by rw [g₁,f₁]; simp)
        have sv : (scan B f (v :: rest)).value = (scan B f rest).value ∧
            (scan B f (v :: rest)).ticks =
              (traverse o c x j (drop m v)).ticks + 2 + (scan B f rest).ticks := by
          simp [scan,hv,e,hf]
        refine ⟨s',t₁+t'+1,.step go r₁ r',?_,?_⟩
        · rw [sv.1]
          exact rep'
        rw [sv.2]
        nlinarith
      | some u =>
        rw [e] at rep
        have stop : s₁ (.go (j+1)) = false := by rw [g₁,rep.1]; simp
        have sv : (scan B f (v :: rest)).value = some u ∧
            (scan B f (v :: rest)).ticks = (traverse o c x j (drop m v)).ticks + 2 := by
          simp [scan,hv,e,hf]
        refine ⟨s₁,t₁+1+1,.step go r₁ (.exit stop),?_,?_⟩
        · rw [sv.1]
          exact rep
        rw [sv.2]
        nlinarith
    · rw [ite_eq_right hv] at res
      obtain ⟨f₁,le₁⟩ := res
      obtain ⟨s',t',r',rep',le'⟩ := ih (pre ++ [v]) hl' k k' s₁ ⟨z₁,i₁,f₁⟩ m₁ b₁ w₁
        (by rw [g₁,f₁]; simp)
      have sv : (scan B f (v :: rest)).value = (scan B f rest).value ∧
          (scan B f (v :: rest)).ticks = 1 + (scan B f rest).ticks := by
        simp [scan,hv,Run.pre]
      refine ⟨s',t₁+t'+1,.step go r₁ r',?_,?_⟩
      · rw [sv.1]
        exact rep'
      rw [sv.2]
      nlinarith

/-- A node simulates the schedule when its continuation does. -/
lemma node_sim {j : ℕ} {next : Cmd (Slot X V)}
    {g : Mask V → Run (Option (Mask V))} {s : Store (Slot X V)} (h : Ready x s)
    (hn : ∀ s₁ : Store (Slot X V), Ready x s₁ →
      (∀ u, s₁ (.mask j u) = s (.mask j u)) →
      (∀ u, s₁ (.out j u) = c.run (Sum.elim x fun v => s (.mask j v)) u) →
      ∃ s' t, Runs next s₁ s' t ∧
        Reports s' (g (c.run (Sum.elim x fun v => s (.mask j v)))).value ∧
        t ≤ 2*n₀+2 + (7*n₀+7) * (g (c.run (Sum.elim x fun v => s (.mask j v)))).ticks) :
    ∃ s' t, Runs (nodeAt o c j next) s s' t ∧
      Reports s' (node c x (fun v => s (.mask j v)) g).value ∧
      t ≤ (7*n₀+7) * (node c x (fun v => s (.mask j v)) g).ticks := by
  have cnt : o.items.length = n₀ := o.count
  obtain ⟨B,hB⟩ : ∃ B, c.run (Sum.elim x fun v => s (.mask j v)) = B := ⟨_,rfl⟩
  rw [hB] at hn
  obtain ⟨ev,et⟩ := node_eval o c x (fun v => s (.mask j v)) g hB
  have w : Wiring (Slot.zero : Slot X V) (operand j) Slot.tape :=
    ⟨by simp,fun t i => by cases i <;> simp [operand],fun t u e => Slot.tape.inj e⟩
  obtain ⟨s₁,r₁,out₁,keep₁⟩ := net_run w c o.items (.out j) o.nodup
    (fun _ _ e => (Slot.out.inj e).2) (by simp) (by simp)
    (fun _ i => by cases i <;> simp [operand]) s h.zero
  have hx : (fun i => s (operand j i)) = Sum.elim x fun v => s (.mask j v) := by
    funext i
    cases i with
    | inl a => simp [operand,h.input]
    | inr v => simp [operand]
  have out (u : V) : s₁ (.out j u) = B u := by
    rw [out₁ u (o.full u),hx,hB]
  have far₁ (z : Slot X V) (ht : ∀ t, z ≠ .tape t) (ho : ∀ u, z ≠ .out j u) :
      s₁ z = s z := keep₁ z (fun t _ => (ht t).symm) fun u _ => (ho u).symm
  obtain ⟨s₂,r₂,bad₂,keep₂⟩ := run_orInto (.bad j) o.items (.out j) (fun _ _ => by simp) s₁
  have hbad : s₂ (.bad j) = o.items.any B := by
    rw [bad₂]
    exact any_eq_of fun u _ => out u
  have far₂ (z : Slot X V) (ht : ∀ t, z ≠ .tape t) (ho : ∀ u, z ≠ .out j u)
      (hb : z ≠ .bad j) : s₂ z = s z := (keep₂ z hb).trans (far₁ z ht ho)
  have ready : Ready x s₂ :=
    ⟨(far₂ _ (by simp) (by simp) (by simp)).trans h.zero,
      fun i => (far₂ _ (by simp) (by simp) (by simp)).trans (h.input i),
      (far₂ _ (by simp) (by simp) (by simp)).trans h.found⟩
  by_cases hb : o.items.any B = true
  · obtain ⟨s',t,rn,rep,le⟩ := hn s₂ ready (fun u => far₂ _ (by simp) (by simp) (by simp))
      fun u => (keep₂ _ (by simp)).trans (out u)
    refine ⟨s',_,r₁.seq (r₂.seq (Runs.yes (by rw [hbad,hb]) rn)),?_,?_⟩
    · rw [ev,ite_eq_left hb]
      exact rep
    rw [et,ite_eq_left hb]
    have a₁ : c.ops.length ≤ (7*n₀+7) * c.ops.length := Nat.le_mul_of_pos_left _ (by omega)
    have a₂ : 2 * (3*n₀+2) ≤ (7*n₀+7) * (3*n₀+2) := Nat.mul_le_mul_right _ (by omega)
    nlinarith
  · have hb' : o.items.any B = false := by simpa using hb
    obtain ⟨s₄,r₄,res₄,keep₄⟩ := each_gates o.items (fun _ a _ => a) (fun v => .mask j v)
      (fun v => .mask j v) (fun v => .result v) o.nodup
      (fun _ _ _ _ ne => ⟨by simp [ne],by simp,by simp⟩) (Function.update s₂ .found true)
    have rr : Runs (reportAt o j) s₂ s₄ (1 + o.items.length) := (run_put true _ s₂).seq r₄
    refine ⟨s₄,_,r₁.seq (r₂.seq (Runs.no (by rw [hbad,hb']) rr)),?_,?_⟩
    · rw [ev,ite_eq_right hb]
      refine ⟨?_,fun u => ?_⟩
      · rw [keep₄ .found (by simp)]
        exact Function.update_self ..
      rw [res₄ u (o.full u)]
      show Function.update s₂ .found true (.mask j u) = s (.mask j u)
      rw [Function.update_of_ne (show Slot.mask j u ≠ Slot.found by simp)]
      exact far₂ _ (by simp) (by simp) (by simp)
    rw [et,ite_eq_right hb]
    have := Nat.le_mul_of_pos_left (c.ops.length + 3*n₀ + 1 + (n₀+2))
      (show 0 < 7*n₀+7 by omega)
    nlinarith

/-- Every depth of the program simulates the schedule. -/
theorem level_sim : ∀ j, Simulates o c x j (levelAt o c j)
  | 0 => by
    intro s h
    exact node_sim o (j := 0) (next := .nop) (g := fun _ => Circuit.failure V) h
      fun s₁ h₁ _ _ => ⟨s₁,0,.nop s₁,h₁.found,Nat.zero_le _⟩
  | j+1 => by
    intro s h
    have ih := level_sim j
    have cnt : o.items.length = n₀ := o.count
    refine node_sim o (j := j+1) (next := scanAt o j (levelAt o c j))
      (g := fun B => scan B (fun v => traverse o c x j (drop (fun v => s (.mask (j+1) v)) v))
        o.items) h fun s₁ h₁ hm hB => ?_
    -- every label is pending
    obtain ⟨s₂,r₂,wait₂,keep₂⟩ := each_gates o.items (fun _ _ _ => true) (.wait (j+1))
      (.wait (j+1)) (.wait (j+1)) o.nodup (fun _ _ _ _ ne => ⟨by simp [ne],by simp [ne],
        by simp [ne]⟩) s₁
    have far₂ (z : Slot X V) (hz : ∀ u, z ≠ .wait (j+1) u) : s₂ z = s₁ z :=
      keep₂ z fun u _ => (hz u).symm
    have w₂ (u : V) : s₂ (.wait (j+1) u) = decide (u ∈ o.items) := by
      rw [wait₂ u (o.full u)]
      simp [o.full u]
    obtain ⟨s₃,r₃,go₃,keep₃⟩ := run_go o (j+1) o.items s₂ w₂
    have far₃ (z : Slot X V) (hz : ∀ u, z ≠ .wait (j+1) u) (hg : z ≠ .go (j+1)) :
        s₃ z = s₁ z := (keep₃ z hg).trans (far₂ z hz)
    have ready : Ready x s₃ :=
      ⟨(far₃ _ (by simp) (by simp)).trans h₁.zero,
        fun i => (far₃ _ (by simp) (by simp)).trans (h₁.input i),
        (far₃ _ (by simp) (by simp)).trans h₁.found⟩
    have f₂ : s₂ .found = false := (far₂ _ (by simp)).trans h₁.found
    obtain ⟨s',t,r',rep,le⟩ := scan_sim o ih (fun v => s (.mask (j+1) v))
      (c.run (Sum.elim x fun v => s (.mask (j+1) v))) o.items [] rfl o.items.length le_rfl s₃
      ready (fun u => (far₃ _ (by simp) (by simp)).trans (hm u))
      (fun u => (far₃ _ (by simp) (by simp)).trans (hB u))
      (fun u => by rw [keep₃ (.wait (j+1) u) (by simp),w₂])
      (by rw [go₃,f₂]; simp)
    refine ⟨s',_,r₂.seq (r₃.seq r'),rep,?_⟩
    linarith

/-- The whole program: the answer of `traverse` from the full set, at most `7n+7`
machine steps per tick plus the initialization. -/
theorem search_sim (d : ℕ) (s : Store (Slot X V)) (h0 : s .zero = false)
    (hi : ∀ i, s (.input i) = x i) :
    ∃ s' t, Runs (searchCmd o c d) s s' t ∧ answer s' = (traverse o c x d fun _ => true).value ∧
      t ≤ (7*n₀+7) * (traverse o c x d fun _ => true).ticks + n₀ + 1 := by
  have cnt : o.items.length = n₀ := o.count
  obtain ⟨s₂,r₂,mask₂,keep₂⟩ := each_gates o.items (fun _ _ _ => true) (.mask d) (.mask d)
    (.mask d) o.nodup (fun _ _ _ _ ne => ⟨by simp [ne],by simp [ne],by simp [ne]⟩)
    (Function.update s .found false)
  have far (z : Slot X V) (hz : ∀ u, z ≠ .mask d u) (hf : z ≠ .found) :
      s₂ z = s z :=
    (keep₂ z fun u _ => (hz u).symm).trans (Function.update_of_ne hf ..)
  have ready : Ready x s₂ :=
    ⟨(far _ (by simp) (by simp)).trans h0,fun i => (far _ (by simp) (by simp)).trans (hi i),
      by rw [keep₂ .found (by simp)]; exact Function.update_self ..⟩
  have full : (fun v => s₂ (.mask d v)) = fun _ => true := funext fun u => mask₂ u (o.full u)
  obtain ⟨s',t,r',rep,le⟩ := level_sim o (c := c) d s₂ ready
  rw [full] at rep le
  refine ⟨s',_,(run_put false _ s).seq (r₂.seq r'),answer_of rep,?_⟩
  linarith

end Simulation

section Resources
variable (o : Emit.Order V) (c : Net (X ⊕ V) V)

/-- The code grows linearly with the depth. -/
theorem level_code (j : ℕ) :
    (levelAt o c j).size = 2*c.ops.length + 6*n₀ + 13 + j * (2*c.ops.length + 24*n₀ + 43) := by
  have cnt : o.items.length = n₀ := o.count
  induction j with
  | zero =>
    simp only [levelAt,nodeAt,fireAt,netCmd,reportAt,orInto,put,copy,Cmd.size,size_tape,
      size_each_gate,cnt]
    omega
  | succ j ih =>
    simp only [levelAt,nodeAt,fireAt,netCmd,reportAt,orInto,put,copy,Cmd.size,size_tape,
      size_each_gate,size_each_pair,cnt,scanAt,stepAt,pickAt,goAt,ih]
    ring

theorem search_code (d : ℕ) :
    (searchCmd o c d).size ≤ (d+1) * (2*c.ops.length + 24*n₀ + 43) + 2*n₀ + 4 := by
  have cnt : o.items.length = n₀ := o.count
  simp only [searchCmd,Cmd.size,put,size_each_gate,cnt,level_code]
  nlinarith

/-- Cells that the search at depth `d` may mention. -/
def Allowed (g d : ℕ) : Slot X V → Prop
  | .zero | .found | .input _ | .result _ => True
  | .tape t => t < g
  | .mask k _ | .out k _ | .wait k _ | .cur k _ | .both k _ | .bad k | .seen k | .hit k
  | .go k => k ≤ d

omit [Fintype V] in
lemma allowed_succ {g d : ℕ} {z : Slot X V} (h : Allowed g d z) : Allowed g (d+1) z := by
  cases z <;> simp only [Allowed] at h ⊢ <;> omega

theorem level_uses : ∀ j, (levelAt o c j).Uses (Allowed c.ops.length j) := by
  have hf (j : ℕ) : (fireAt o c j).Uses (Allowed c.ops.length j) :=
    uses_net (by simp [Allowed]) (fun i => by cases i <;> simp [operand,Allowed])
      (fun u hu => by simpa [Allowed] using hu) (fun _ => by simp [Allowed])
  intro j
  induction j with
  | zero => simp [levelAt,nodeAt,hf,reportAt,orInto,put,copy,Cmd.Uses,Allowed]
  | succ j ih =>
    have ih' : (levelAt o c j).Uses (Allowed c.ops.length (j+1)) :=
      ih.mono fun _ => allowed_succ
    simp [levelAt,nodeAt,hf,reportAt,orInto,put,copy,Cmd.Uses,Allowed,scanAt,stepAt,pickAt,
      goAt,ih']

/-- Every cell other than the data is a register, a shared cell or a cell of one of the
`d+1` frames: five rows and four flags per depth. -/
def place (g d : ℕ) : (Fin g ⊕ Option (Option V)) ⊕ (Fin (d+1) × (Fin 5 × V ⊕ Fin 4)) →
    Slot X V
  | .inl (.inl t) => .tape t
  | .inl (.inr none) => .zero
  | .inl (.inr (some none)) => .found
  | .inl (.inr (some (some v))) => .result v
  | .inr (k,.inl (i,v)) => match i.val with
    | 0 => .mask k v
    | 1 => .out k v
    | 2 => .wait k v
    | 3 => .cur k v
    | _ => .both k v
  | .inr (k,.inr i) => match i.val with
    | 0 => .bad k
    | 1 => .seen k
    | 2 => .hit k
    | _ => .go k

def room (g d : ℕ) : Finset (Slot X V) := univ.image (place g d)

lemma mem_room {g d : ℕ} {z : Slot X V} (h : Allowed g d z) (hz : ∀ i, z ≠ .input i) :
    z ∈ room g d := by
  simp only [room,mem_image,mem_univ,true_and]
  cases z with
  | zero => exact ⟨.inl (.inr none),rfl⟩
  | input i => exact (hz i rfl).elim
  | tape t => exact ⟨.inl (.inl ⟨t,h⟩),rfl⟩
  | found => exact ⟨.inl (.inr (some none)),rfl⟩
  | result v => exact ⟨.inl (.inr (some (some v))),rfl⟩
  | mask k v => exact ⟨.inr (⟨k,Nat.lt_succ_of_le h⟩,.inl (0,v)),rfl⟩
  | out k v => exact ⟨.inr (⟨k,Nat.lt_succ_of_le h⟩,.inl (1,v)),rfl⟩
  | wait k v => exact ⟨.inr (⟨k,Nat.lt_succ_of_le h⟩,.inl (2,v)),rfl⟩
  | cur k v => exact ⟨.inr (⟨k,Nat.lt_succ_of_le h⟩,.inl (3,v)),rfl⟩
  | both k v => exact ⟨.inr (⟨k,Nat.lt_succ_of_le h⟩,.inl (4,v)),rfl⟩
  | bad k => exact ⟨.inr (⟨k,Nat.lt_succ_of_le h⟩,.inr 0),rfl⟩
  | seen k => exact ⟨.inr (⟨k,Nat.lt_succ_of_le h⟩,.inr 1),rfl⟩
  | hit k => exact ⟨.inr (⟨k,Nat.lt_succ_of_le h⟩,.inr 2),rfl⟩
  | go k => exact ⟨.inr (⟨k,Nat.lt_succ_of_le h⟩,.inr 3),rfl⟩

lemma card_room (g d : ℕ) :
    (room g d : Finset (Slot X V)).card ≤ g + n₀ + 2 + (d+1)*(5*n₀+4) := by
  refine card_image_le.trans (le_of_eq ?_)
  simp only [card_univ,Fintype.card_sum,Fintype.card_prod,Fintype.card_option,Fintype.card_fin]
  ring

/-- The cells a program mentions other than the data. -/
def work (p : Cmd (Slot X V)) : Finset (Slot X V) := p.cells.filter fun z => ∀ i, z ≠ .input i

/-- The search stores at most the registers, the shared cells and `d+1` frames besides the
data, and its code is linear in the depth. -/
theorem search_room (d : ℕ) :
    (work (searchCmd o c d)).card ≤ c.ops.length + n₀ + 2 + (d+1)*(5*n₀+4) := by
  have uses : (searchCmd o c d).Uses (Allowed c.ops.length d) :=
    ⟨by simp [put,Cmd.Uses,Allowed],by simp [put,Cmd.Uses,Allowed],level_uses o c d⟩
  refine (card_le_card fun z hz => ?_).trans (card_room c.ops.length d)
  rw [work,mem_filter] at hz
  exact mem_room (uses.cells z hz.1) hz.2

end Resources

/-- Any obstruction oracle on cells. An engine of at most `g` instructions that
reports `bad`, an obstruction map of at most `L+2` labels for `good`: the search
from the full set answers within `target` after at most `7n+7` steps per tick of
its schedule. `cap` moves the capped budget of the full set to the uncapped
one. `search_code` and `search_room` bound the code and the cells. -/
theorem cell_search_run (o : Emit.Order V) (c : Net (X ⊕ V) V) (x : X → Bool)
    (bad : Finset V → Finset V) (good : Finset V → Prop) {g L : ℕ}
    (hg : c.ops.length ≤ g) (h : Serves c x bad) (spec : Obstructions good bad)
    (size : ∀ S, (bad S).card ≤ L+2) {target : Finset V → Prop} (m : ℕ)
    (cap : ∀ U, Fits good univ (min m n₀) U ↔ Fits target univ m U) :
    ∀ s : Store (Slot X V), s .zero = false → (∀ i, s (.input i) = x i) →
      ∃ s' u, Runs (searchCmd o c (min m n₀)) s s' u ∧
        answer s' = (traverse o c x (min m n₀) (fun _ => true)).value ∧
        AnswerOf target m (answer s') ∧
        u ≤ (7*n₀+7) * time n₀ g L (min m n₀) + n₀ + 1 := by
  intro s h0 hi
  obtain ⟨s',u,r,e,bd⟩ := search_sim o (c := c) (x := x) (min m n₀) s h0 hi
  refine ⟨s',u,r,e,?_,bd.trans ?_⟩
  · rw [e]
    exact search_answer_of o h spec m cap
  · have bill := traversal_bill_of o h hg size (min m n₀) univ
    rw [start_mask] at bill
    have := Nat.mul_le_mul_left (7*n₀+7) bill.1
    linarith

/-- The generated engine and the depth-first search on cells: the answer of `searchBits`
after at most `7n+7` steps per tick of its schedule, with code linear in the depth and
storage for the registers, the shared cells and one frame per depth. -/
theorem cell_recognition [Fintype I] [Emit.Enum V] [Emit.Enum I] [DecidableEq V] (b L : ℕ) :
    let n := Fintype.card V
    let t := cap V L
    let g := obstructionGates n (Fintype.card I) b t
    let c := oracleNet V I b t
    c.ops.length ≤ g ∧ ∀ (o : Emit.Order V) (m : ℕ),
      let d := min m n
      (searchCmd o c d).size ≤ (d+1) * (2*g + 24*n + 43) + 2*n + 4 ∧
      (work (searchCmd o c d)).card ≤ g + n + 2 + (d+1)*(5*n+4) ∧
      ∀ (a : Instance V I b) (s : Store (Slot (Address V I b) V)),
        s .zero = false → (∀ i, s (.input i) = fields a i) →
        ∃ s' u, Runs (searchCmd o c d) s s' u ∧
          answer s' = (searchBits o c (fields a) m).value ∧ SearchAnswer a L m (answer s') ∧
          u ≤ (7*n+7) * time n g t d + n + 1 := by
  have le := oracle_size (V := V) (I := I) b (cap V L)
  refine ⟨le,fun o m => ⟨?_,?_,fun a s h0 hi => ?_⟩⟩
  · have := Nat.mul_le_mul_left (min m n₀ + 1)
      (show 2*(oracleNet V I b (cap V L)).ops.length + 24*n₀ + 43 ≤
        2*obstructionGates n₀ (Fintype.card I) b (cap V L) + 24*n₀ + 43 by omega)
    have := search_code o (oracleNet V I b (cap V L)) (min m n₀)
    linarith
  · have := search_room o (oracleNet V I b (cap V L)) (min m n₀)
    linarith
  obtain ⟨s',u,r,e,ans,bd⟩ := cell_search_run o (oracleNet V I b (cap V L)) (fields a)
    (emittedIn (Emit.Enum.items V) a (cap V L)) (a.N.Admits a.w (cap V L))
    (g := obstructionGates n₀ (Fintype.card I) b (cap V L)) (L := cap V L)
    (oracle_size (V := V) (I := I) b (cap V L)) (oracle_run a (cap V L))
    (emitted_spec a (cap V L) (Emit.Enum.full (I := V)))
    (emitted_card a (cap V L) (Emit.Enum.full (I := V))) m
    (fun U => capped_fit a L m univ U) s h0 hi
  rw [searchBits]
  exact ⟨s',u,r,e,ans,bd⟩

end ATSPCore.Cells
