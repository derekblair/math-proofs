import MathProofs.PolyspacePoset.Words

/-! Insert a fixed set of distinct free labels after the first suffix token.
The inverse removes a specified label and records its unique position. -/

namespace PolyspacePoset

open Finset

variable {α : Type*}

/-- Insert just after the token numbered i, starting with token zero. -/
def put (x : α) (w : List α) (i : ℕ) : List α :=
  w.take (i+1) ++ x :: w.drop (i+1)

private theorem unique_mark {x : α} {a b c d : List α} (ha : x ∉ a) (hc : x ∉ c)
    (he : a ++ x :: b = c ++ x :: d) : a = c ∧ b = d := by
  rcases List.append_eq_append_iff.mp he with ⟨u,rfl,hu⟩ | ⟨u,rfl,hu⟩
  · cases u with
    | nil => simpa using congrArg List.tail hu
    | cons y u =>
      have hy : x = y := (List.cons.inj hu).1
      exact False.elim (hc (List.mem_append.mpr (.inr (by simp [hy]))))
  · cases u with
    | nil => simpa using (congrArg List.tail hu).symm
    | cons y u =>
      have hy : x = y := (List.cons.inj hu).1
      exact False.elim (ha (List.mem_append.mpr (.inr (by simp [hy]))))

theorem put_inj {x : α} {u v : List α} {i j : ℕ}
    (hu : x ∉ u) (hv : x ∉ v) (hi : i < u.length) (hj : j < v.length)
    (he : put x u i = put x v j) : u = v ∧ i = j := by
  have h := unique_mark (a := u.take (i+1)) (c := v.take (j+1))
    (fun e => hu (List.mem_of_mem_take e)) (fun e => hv (List.mem_of_mem_take e)) he
  have e := congrArg List.length h.1
  rw [List.length_take, List.length_take, Nat.min_eq_left hi, Nat.min_eq_left hj] at e
  exact ⟨by simpa using congrArg₂ (· ++ ·) h.1 h.2, Nat.succ.inj e⟩

variable [PartialOrder α] [DecidableEq α]
variable {R B T : Finset α} {r : ℕ} {w : List α} {x : α}

def Free (R B T : Finset α) : Prop :=
  ∀ x ∈ T, x ∉ R ∧ x ∉ B ∧
    ∀ y, y ∈ R ∨ y ∈ B ∨ y ∈ T → ¬ x < y ∧ ¬ y < x

structure TailRow (R B : Finset α) (r : ℕ) (T : Finset α) (s : List α) : Prop where
  row : Row R (B ∪ T) (r + T.card) s
  first : Starts R s
  extras : ∀ x ∈ T, x ∈ s

noncomputable def tails (R B : Finset α) (r : ℕ) (T : Finset α) : Finset (List α) := by
  classical
  exact (words R (B ∪ T) (r + T.card)).filter (TailRow R B r T)

@[simp] theorem mem_tails : w ∈ tails R B r T ↔ TailRow R B r T w := by
  classical
  rw [tails, mem_filter, mem_words]
  exact and_iff_right_of_imp TailRow.row

theorem TailRow.fresh (h : TailRow R B r T w) (hf : Free R B (insert x T))
    (hx : x ∉ T) : x ∉ w := by
  obtain ⟨hr,hb,_⟩ := hf x (mem_insert_self ..)
  intro e
  exact (h.row.allowed x e).elim hr fun u => (mem_union.mp u).elim hb hx

private theorem put_tail (h : TailRow R B r T w)
    (hf : Free R B (insert x T)) (hx : x ∉ T) (i : ℕ) :
    TailRow R B r (insert x T) (put x w i) := by
  let a := w.take (i+1)
  let b := w.drop (i+1)
  have e : a ++ b = w := List.take_append_drop ..
  have aw : ∀ y ∈ a, y ∈ w := fun _ hy => e ▸ List.mem_append.mpr (.inl hy)
  have bw : ∀ y ∈ b, y ∈ w := fun _ hy => e ▸ List.mem_append.mpr (.inr hy)
  have cmp : ∀ y ∈ w, x ≠ y ∧ ¬ x < y ∧ ¬ y < x := by
    intro y hy
    refine ⟨fun eq => h.fresh hf hx (eq ▸ hy), (hf x (mem_insert_self ..)).2.2 y ?_⟩
    rcases h.row.allowed y hy with u|u
    · exact .inl u
    exact .inr ((mem_union.mp u).imp id (fun v => mem_insert_of_mem v))
  have base : Good (a ++ b) := e.symm ▸ h.row.good
  obtain ⟨ga,gb,cross⟩ := good_append.mp base
  have g : Good (a ++ x :: b) := by
    refine good_append.mpr ⟨ga, good_cons.mpr ⟨?_,gb⟩, ?_⟩
    · intro y hy
      exact ⟨(cmp y (bw y hy)).1,(cmp y (bw y hy)).2.2⟩
    · intro y hy z hz
      rcases List.mem_cons.mp hz with rfl|hz
      · exact ⟨(cmp y (aw y hy)).1.symm,(cmp y (aw y hy)).2.1⟩
      · exact cross y hy z hz
  have keep : ∀ y ∈ w, y ∈ a ++ x :: b := by
    intro y hy
    rw [← e, List.mem_append] at hy
    exact List.mem_append.mpr (hy.imp id (List.mem_cons_of_mem _))
  refine ⟨⟨g, fun y hy => keep y (h.row.core y hy), ?_, ?_⟩, ?_, ?_⟩
  · intro y hy
    change y ∈ a ++ x :: b at hy
    simp only [List.mem_append, List.mem_cons] at hy
    have sub : ∀ z ∈ w, z ∈ R ∨ z ∈ B ∪ insert x T := by
      intro z hz
      exact (h.row.allowed z hz).imp id (fun f =>
        mem_union.mpr ((mem_union.mp f).imp id (fun u => mem_insert_of_mem u)))
    rcases hy with hy|rfl|hy
    · exact sub _ (aw _ hy)
    · exact .inr (mem_union_right _ (mem_insert_self ..))
    · exact sub _ (bw _ hy)
  · change (a ++ x :: b).length = _
    have len := congrArg List.length e
    rw [List.length_append, h.row.size] at len
    rw [List.length_append, List.length_cons, card_insert_of_notMem hx]
    omega
  · obtain ⟨z,hz,t,rfl⟩ := h.first
    exact ⟨z,hz,_,rfl⟩
  · intro y hy
    rcases mem_insert.mp hy with rfl|hy
    · exact List.mem_append.mpr (.inr List.mem_cons_self)
    · exact keep y (h.extras y hy)

private theorem remove_tail (h : TailRow R B r (insert x T) w)
    (hf : Free R B (insert x T)) (hx : x ∉ T) :
    ∃ u i, TailRow R B r T u ∧ i < R.card+r+T.card ∧ put x u i = w := by
  obtain ⟨z,hz,t,rfl⟩ := h.first
  have nx := (hf x (mem_insert_self ..)).1
  have xt := (List.mem_cons.mp (h.extras x (mem_insert_self ..))).resolve_left
    (fun e => nx (e.symm ▸ hz))
  obtain ⟨a,b,rfl⟩ := List.append_of_mem xt
  let p := z :: a
  have gg : Good (p ++ x :: b) := h.row.good
  obtain ⟨gp,gxb,cr⟩ := good_append.mp gg
  obtain ⟨xb,gb⟩ := good_cons.mp gxb
  have g : Good (p ++ b) := good_append.mpr
    ⟨gp,gb,fun y hy v hv => cr y hy v (List.mem_cons_of_mem _ hv)⟩
  have no : x ∉ p ++ b := by
    intro e
    exact (List.mem_append.mp e).elim
      (fun u => (cr x u x List.mem_cons_self).1 rfl) (fun u => (xb x u).1 rfl)
  have iffmem (y : α) : y ∈ z :: (a ++ x :: b) ↔ y = x ∨ y ∈ p ++ b := by
    change y ∈ p ++ x :: b ↔ _
    simp only [List.mem_append, List.mem_cons]
    grind
  have len := h.row.size
  change (p ++ x :: b).length = _ at len
  simp only [List.length_append, List.length_cons, card_insert_of_notMem hx] at len
  refine ⟨p ++ b, a.length, ⟨⟨g,?_,?_,?_⟩,⟨z,hz,_,rfl⟩,?_⟩,?_,?_⟩
  · intro y hy
    exact ((iffmem y).mp (h.row.core y hy)).resolve_left (fun e => nx (e ▸ hy))
  · intro y hy
    rcases h.row.allowed y ((iffmem y).mpr (.inr hy)) with u|u
    · exact .inl u
    refine .inr (mem_union.mpr ((mem_union.mp u).imp id ?_))
    exact fun t => (mem_insert.mp t).resolve_left (fun e => no (e ▸ hy))
  · rw [List.length_append]
    omega
  · intro y hy
    exact ((iffmem y).mp (h.extras y (mem_insert_of_mem hy))).resolve_left
      (fun e => hx (e ▸ hy))
  · dsimp [p] at len
    omega
  · change (p ++ b).take p.length ++ x :: (p ++ b).drop p.length = p ++ x :: b
    rw [List.take_left, List.drop_left]

theorem tails_step (hf : Free R B (insert x T)) (hx : x ∉ T) (r : ℕ) :
    (tails R B r (insert x T)).card = (tails R B r T).card * (R.card+r+T.card) := by
  rw [← card_range (R.card+r+T.card), ← card_product]
  symm
  apply card_bij (fun v _ => put x v.1 v.2)
  · intro v h
    exact mem_tails.mpr (put_tail (mem_tails.mp (mem_product.mp h).1) hf hx v.2)
  · rintro ⟨u,i⟩ h ⟨v,j⟩ h' he
    obtain ⟨a,b⟩ := mem_product.mp h
    obtain ⟨c,d⟩ := mem_product.mp h'
    have hu := mem_tails.mp a
    have hv := mem_tails.mp c
    have hi : i < u.length := by rw [hu.row.size, ← Nat.add_assoc]; exact mem_range.mp b
    have hj : j < v.length := by rw [hv.row.size, ← Nat.add_assoc]; exact mem_range.mp d
    exact Prod.ext_iff.mpr (put_inj (hu.fresh hf hx) (hv.fresh hf hx) hi hj he)
  · intro w hw
    obtain ⟨u,i,h,hi,e⟩ := remove_tail (mem_tails.mp hw) hf hx
    exact ⟨(u,i),mem_product.mpr ⟨mem_tails.mpr h,mem_range.mpr hi⟩,e⟩

omit [DecidableEq α] in
theorem first_core (hr : R.Nonempty) (hb : ∀ b ∈ B, ∃ y ∈ R, y < b)
    (h : Row R B r w) : Starts R w := by
  obtain ⟨v,hv⟩ := hr
  cases w with
  | nil => exact False.elim (by simpa using h.core v hv)
  | cons z t =>
    rcases h.allowed z List.mem_cons_self with hz|hz
    · exact ⟨z,hz,t,rfl⟩
    obtain ⟨u,hu,lt⟩ := hb z hz
    have ut := (List.mem_cons.mp (h.core u hu)).resolve_left (ne_of_lt lt)
    exact False.elim ((good_cons.mp h.good).1 u ut |>.2 <| lt)

theorem tails_card (hr : R.Nonempty) (hb : ∀ b ∈ B, ∃ y ∈ R, y < b)
    (hf : Free R B T) (r : ℕ) :
    (tails R B r T).card = countRow R B r * (R.card+r).ascFactorial T.card := by
  induction T using Finset.induction_on with
  | empty =>
    have he : tails R B r ∅ = words R B r := by
      ext w
      rw [mem_tails,mem_words]
      constructor
      · intro h
        simpa using h.row
      · intro h
        exact ⟨by simpa using h, first_core hr hb h, by simp⟩
    simp [he,countRow]
  | @insert x T hx ih =>
    have sub : Free R B T := by
      intro y hy
      obtain ⟨ny,by',free⟩ := hf y (mem_insert_of_mem hy)
      exact ⟨ny,by',fun z hz =>
        free z (hz.imp id (fun u => u.imp id (fun v => mem_insert_of_mem v)))⟩
    rw [tails_step hf hx, ih sub, card_insert_of_notMem hx, Nat.ascFactorial_succ,
      Nat.mul_assoc, Nat.mul_comm ((R.card+r).ascFactorial T.card)]

end PolyspacePoset
