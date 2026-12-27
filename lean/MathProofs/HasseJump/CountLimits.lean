import MathProofs.HasseJump.CountSchedule

/-! # Numbers of instructions, operands and cells for the separator plan -/

namespace HasseJump.CountProgram.Builder
open Sheets Frontier.Schedule HasseTreedepth Param

/-- Every address fits in the final store. The semantic invariant in
CountBatch separately justifies each use at the time of emission. -/
def Bounded (p : Plan) (m : ℕ) : Prop :=
  ∀ l ∈ p, l.length ≤ m ∧ ∀ e ∈ l, e.1 ≤ p.length+1 ∧ e.2 ≤ p.length+1

variable {p : Plan} {m : ℕ} {α : Type}

theorem Bounded.write_line (h : Bounded p m) {l : Line} (hl : l.length ≤ m) :
    Bounded (write p l) m := by
  intro t ht
  rw [write_length]
  rcases List.mem_append.mp ht with old|new
  · obtain ⟨len,atMost⟩ := h t old
    refine ⟨len,fun e he => ?_⟩
    exact ⟨Nat.le_succ_of_le (atMost e he).1,Nat.le_succ_of_le (atMost e he).2⟩
  · have eq := List.mem_singleton.mp new
    subst t
    refine ⟨by simpa only [relative,List.length_map] using hl,?_⟩
    intro e he
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp he
    exact ⟨Nat.le_succ_of_le (Nat.sub_le _ _),Nat.le_succ_of_le (Nat.sub_le _ _)⟩

theorem batch_length [DecidableEq α] (p : Plan) (f : α → Line) (xs : List α) :
    (batch p f xs).1.length = p.length + 2*xs.length := by
  induction xs with
  | nil => simp [batch]
  | cons u us ih =>
    simp only [batch,save,write_length,List.length_cons,ih]
    omega

theorem Bounded.batch_rows [DecidableEq α] (h : Bounded p m) (pos : 1 ≤ m)
    {f : α → Line} {xs : List α} (small : ∀ u, (f u).length ≤ m) :
    Bounded (batch p f xs).1 m := by
  induction xs with
  | nil => exact h
  | cons u us ih =>
    exact (ih.write_line (small u)).write_line (l := [(0,(batch p f us).1.length+2)]) pos

def capacity (k : ℕ) := (k+1)^k * 4^k

def operands (a : ℕ) := a * (a*a) + a + 1

def lines (n a : ℕ) := 2 * (2*n+1) * a

private theorem flat_length (xs : List α) (f : α → Line) (h : ∀ u, (f u).length ≤ m) :
    (xs.flatMap f).length ≤ xs.length * m := by
  rw [List.length_flatMap]
  exact sum_map_le_of_mem fun u _ => h u

variable {V : Type} [DecidableEq V] {k : ℕ}

omit [DecidableEq V] in
theorem root_size {s : Frontier.Schedule V} {b n : ℕ} (h : s.Fits b n) :
    s.root.length ≤ b := by
  cases s <;> rw [Frontier.Schedule.Fits] at h <;> exact h.1

theorem orders_length {b : List V} (hb : b.length ≤ k) :
    (orders b).length ≤ capacity k := by
  have h := (List.toFinset_card_le b).trans hb
  rw [orders,Finset.length_toList,Finset.card_univ]
  refine (order_bound _).trans (le_trans ?_
    (Nat.le_mul_of_pos_right ((k+1)^k) (show 0 < 4^k from Nat.pow_pos (by decide))))
  exact (Nat.pow_le_pow_left (Nat.add_le_add_right h 1) _).trans
    (Nat.pow_le_pow_right (by omega) h)

theorem select_length (a b : Names) (r u : Row) (d : ℤ) :
    (selectTerm a b r u d).length ≤ 1 := by
  unfold selectTerm
  split <;> simp [term]

theorem visit_length (b c : List V) (xs : List Row) (f : Row → Sink)
    (h : ∀ t u d, (f t u d).length ≤ m) (s : Row) (z : ℤ) :
    (visit b c xs f s z).length ≤ xs.length * m := by
  simp only [visit,via]
  apply flat_length
  intro t
  split
  · split
    · exact h _ _ _
    · exact Nat.zero_le _
  · exact Nat.zero_le _

variable [Fintype V] (rule : Rule V) (w : Weight V)

theorem layout_length (s : Frontier.Schedule V) (E : Arcs V) (hs : s.root.length ≤ k) :
    (layout w s E).length ≤ capacity k := by
  have h := optimal_bound (fun _ _ => True) w s E
  rw [as_rows,List.length_map] at h
  refine h.trans (Nat.mul_le_mul ?_ (Nat.pow_le_pow_right (by decide) hs))
  exact (Nat.pow_le_pow_left (Nat.le_succ_of_le hs) _).trans
    (Nat.pow_le_pow_right (by omega) hs)

private theorem seed_length (b : List V) (E : Arcs V) (f : Sink)
    (h : ∀ u d, (f u d).length ≤ m) :
    (seed rule w b E f).length ≤ (orders b).length * m := by
  simp only [seed]
  apply flat_length
  intro a
  split
  · exact h _ _
  · exact Nat.zero_le _

private theorem tip_le {a : ℕ} (ha : capacity k ≤ a) (b : List V) (E : Arcs V) (hb : b.length ≤ k) (r : Row) :
    (tipLine rule w b E r).length ≤ operands a := by
  have z := seed_length rule w b E _ (select_length (1,0) (1,0) r)
  rw [Nat.mul_one] at z
  exact z.trans ((orders_length hb).trans (by unfold operands; omega))

theorem tip_length (b : List V) (E : Arcs V) (hb : b.length ≤ k) (r : Row) :
    (tipLine rule w b E r).length ≤ operands (capacity k) :=
  tip_le rule w le_rfl b E hb r

private theorem fork_le {a : ℕ} (ha : capacity k ≤ a) (b c e : List V) (xs ys : List Row) (i j : Row → Names)
    (hb : b.length ≤ k) (hx : xs.length ≤ a) (hy : ys.length ≤ a)
    (r : Row) : (forkLine rule w b c e xs ys i j r).length ≤ operands a := by
  have inner (x : Row) (u : Row) (d : ℤ) :
      (visit b e ys (fun y => selectTerm (i x) (j y) r) u d).length ≤ a := by
    have h := visit_length b e ys (fun y => selectTerm (i x) (j y) r)
      (fun y => select_length (i x) (j y) r) u d
    rw [Nat.mul_one] at h
    exact h.trans hy
  have outer := visit_length b c xs
    (fun x => visit b e ys fun y => selectTerm (i x) (j y) r) inner
  refine (seed_length rule w b noArcs _ outer).trans ?_
  exact (Nat.mul_le_mul ((orders_length hb).trans ha) (Nat.mul_le_mul_right _ hx)).trans
    (by unfold operands; omega)

theorem fork_length (b c e : List V) (xs ys : List Row) (i j : Row → Names)
    (hb : b.length ≤ k) (hx : xs.length ≤ capacity k) (hy : ys.length ≤ capacity k)
    (r : Row) : (forkLine rule w b c e xs ys i j r).length ≤ operands (capacity k) :=
  fork_le rule w le_rfl b c e xs ys i j hb hx hy r

theorem assembleFor_bounds {a : ℕ} (rows : Layout V) (ha : capacity k ≤ a)
    (small : ∀ (s : Frontier.Schedule V) E, s.root.length ≤ k → (rows s E).length ≤ a)
    (s : Frontier.Schedule V) (E : Arcs V) (p : Plan) {b n : ℕ}
    (h : s.Fits b n) (bk : b ≤ k) (hp : Bounded p (operands a)) :
    Bounded (assembleFor rule w rows s E p).1 (operands a) ∧
      (assembleFor rule w rows s E p).1.length ≤ p.length + lines n a := by
  have pos : 1 ≤ operands a := Nat.succ_le_succ (Nat.zero_le _)
  induction s generalizing E p n with
  | tip xs =>
    rw [Frontier.Schedule.Fits] at h
    obtain ⟨bound,rfl⟩ := h
    have u := bound.trans bk
    have len := small (.tip xs) E u
    simp only [assembleFor]
    refine ⟨hp.batch_rows pos (tip_le rule w ha xs E u),?_⟩
    rw [batch_length]
    simpa only [lines,Nat.mul_zero,Nat.zero_add,Nat.mul_one] using
      Nat.add_le_add_left (Nat.mul_le_mul_left 2 len) p.length
  | fork xs ls l r il ir =>
    rw [Frontier.Schedule.Fits] at h
    obtain ⟨bound,i,j,rfl,hl,hr⟩ := h
    let U := fun x y => E x y && route ls x y
    let W := fun x y => E x y && !route ls x y
    let left := assembleFor rule w rows l U p
    let right := assembleFor rule w rows r W left.1
    obtain ⟨pl,sl⟩ := il U p hl hp
    obtain ⟨pr,sr⟩ := ir W left.1 hr pl
    have u := bound.trans bk
    have lx := small l U ((root_size hl).trans bk)
    have ly := small r W ((root_size hr).trans bk)
    have len := small (.fork xs ls l r) E u
    simp only [assembleFor]
    refine ⟨pr.batch_rows pos (fork_le rule w ha xs l.root r.root _ _ left.2 right.2
      u lx ly),?_⟩
    rw [batch_length]
    have step : lines (i+j+1) a =
        lines i a + lines j a + 2 * a := by
      unfold lines
      ring
    rw [step]
    change right.1.length + 2 * (rows (.fork xs ls l r) E).length ≤ _
    change left.1.length ≤ _ at sl
    change right.1.length ≤ left.1.length + _ at sr
    omega

theorem assemble_bounds (s : Frontier.Schedule V) (E : Arcs V) (p : Plan) {b n : ℕ}
    (h : s.Fits b n) (bk : b ≤ k) (hp : Bounded p (operands (capacity k))) :
    Bounded (assemble rule w s E p).1 (operands (capacity k)) ∧
      (assemble rule w s E p).1.length ≤ p.length + lines n (capacity k) :=
  assembleFor_bounds rule w (layout w) le_rfl (fun t F => layout_length w t F)
    s E p h bk hp

end HasseJump.CountProgram.Builder
