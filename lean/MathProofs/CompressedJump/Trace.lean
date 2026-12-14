import MathProofs.CompressedJump.Batch
import MathProofs.CompressedJump.Expansion
import MathProofs.CompressedJump.Signatures

/-! # Equivalence of power tests and the labelled greedy trace -/
namespace CompressedJump.Batch

open Priority
variable {α : Type*} [PartialOrder α] [DecidableEq α]

/-- At any residual depth above the top copy there is just one cover. -/
theorem chain_step (w : List α) (a : α) (i : Nat) (hi : i+1 < w.count a) :
    Sole (number w) (label a (i+1)) (label a i) := by
  have mem := (mem_number a i w).mpr (by omega)
  have lt : label a (i+1) < label a i := Prod.Lex.lt_iff.mpr (.inr ⟨rfl,Nat.lt_succ_self _⟩)
  have step (y : Label α) (hy : label a (i+1) < y) : label a i ≤ y := by
    obtain ⟨b,j,rfl⟩ := all_labels y
    rcases Prod.Lex.lt_iff.mp hy with ab | ⟨eq,h⟩
    · exact le_of_lt (Prod.Lex.lt_iff.mpr (.inl ab))
    · change a = b at eq
      change j < i+1 at h
      subst b
      exact Prod.Lex.le_iff'.mpr ⟨le_rfl,fun _ => (show j ≤ i by omega)⟩
  refine ⟨⟨mem,lt,fun y _ hy => (step y hy).not_gt⟩,fun y hy => ?_⟩
  exact (lt_or_eq_of_le (step y hy.2.1)).resolve_left (hy.2.2 _ mem lt) |>.symm

def depth (h : α → Nat) (x : Label α) := h (letter x) + OrderDual.ofDual (ofLex x).2

/-- Only one rank comparison per ordered pair, at the first common depth. -/
def keys (h : α → Nat) (r : Label α → Nat) : Keys α where
  bottom := h
  tie b a := r (label b (h a - h b)) ≤ r (label a (h b - h a))

variable {w : List α} {r : Label α → Nat} {sig : Label α → List Nat} {h : α → Nat}

theorem same_depth (s : Sequential r (number w) sig) {a b : α} {i j : Nat}
    (hi : i < w.count a) (hj : j < w.count b) (eq : h a + i = h b + j) :
    (keys h r).tie b a ↔ r (label b j) ≤ r (label a i) := by
  by_cases ne : a = b
  · subst b
    have : i = j := by omega
    subst j; simp [keys]
  let x := fun d => label a (h b - h a + d)
  let y := fun d => label b (h a - h b + d)
  let k := min i j
  have ei : h b - h a + k = i := by unfold k; omega
  have ej : h a - h b + k = j := by unfold k; omega
  have cmp := s.overlap x y k (by
    intro d hd
    simp only [x,y,mem_number]
    exact ⟨by omega,by omega,fun e => ne (label_eq.mp e).1⟩) (by
      intro d hd
      unfold x y
      rw [← Nat.add_assoc,← Nat.add_assoc]
      exact ⟨chain_step _ _ _ (by omega),chain_step _ _ _ (by omega)⟩)
  simp only [x,y,ei,ej,Nat.add_zero] at cmp
  simp only [keys, ← not_lt]; exact not_congr cmp.symm

def inventory (v : List α) (a : α) : Int := v.count a

theorem leads_iff (s : Sequential r (number w) sig) (hd : Depth (depth h) (number w))
    {v : List α} (sub : v.Sublist w) {a b : α} {i j : Nat}
    (hi : v.count a = i+1) (hj : v.count b = j+1) :
    Leads (keys h r) (inventory v) a b ↔ r (label b j) ≤ r (label a i) := by
  have ai : i < w.count a := by have := sub.count_le a; omega
  have bj : j < w.count b := by have := sub.count_le b; omega
  have xa := (mem_number a i w).mpr ai
  have xb := (mem_number b j w).mpr bj
  unfold Leads inventory
  rw [hi,hj,show (keys h r).bottom = h by rfl]
  rcases lt_trichotomy (h a + i) (h b + j) with lt | eq | gt
  · have := s.depth_order hd xa xb lt
    omega
  · rw [same_depth s ai bj eq]
    omega
  · have := s.depth_order hd xb xa gt
    omega

theorem active_iff (v : List α) (a : α) (i : Nat) :
    Available (label a i) (number v) ↔ Active (inventory v) a ∧ v.count a = i+1 := by
  rw [Available,mem_number]
  constructor
  · rintro ⟨hi,ok⟩
    have bound : ¬ i+1 < v.count a := fun lt =>
      ok _ ((mem_number _ _ _).mpr lt) (Prod.Lex.lt_iff.mpr (.inr ⟨rfl,Nat.lt_succ_self i⟩))
    refine ⟨⟨by unfold inventory; omega,fun b ba => ?_⟩,by omega⟩
    have z : ¬ 0 < v.count b := fun pos =>
      ok _ ((mem_number _ _ _).mpr pos) (Prod.Lex.lt_iff.mpr (.inl ba))
    unfold inventory; omega
  · rintro ⟨⟨_,ok⟩,eq⟩
    refine ⟨by omega,fun y hy lt => ?_⟩
    obtain ⟨b,j,rfl⟩ := all_labels y
    have hj := (mem_number _ _ _).mp hy
    rcases Prod.Lex.lt_iff.mp lt with ba | ⟨e,hj'⟩
    · have := ok b ba
      unfold inventory at this; omega
    · change b = a at e
      change i < j at hj'
      subst b; omega

variable [DecidableLE α] [DecidableLE (Label α)]

omit [DecidableEq α] in
theorem incoming (p : Option (Label α)) (x : Label α) (hp : ∀ y ∈ p, ¬ x < y) :
    edge p x = edge (p.map letter) (letter x) := by
  cases p with
  | none => rfl
  | some y =>
    have eq : y ≤ x ↔ letter y ≤ letter x := by
      refine ⟨Prod.Lex.monotone_fst _ _,fun le => Prod.Lex.le_iff'.mpr ⟨le,?_⟩⟩
      intro e
      exact le_of_not_gt fun lt => hp y rfl (Prod.Lex.lt_iff.mpr (.inr ⟨e.symm,lt⟩))
    simp [edge,eq]

theorem run_iff (s : Sequential r (number w) sig) (hd : Depth (depth h) (number w))
    (v : List α) (sub : v.Sublist w) (ok : Legal v) (p : Option (Label α))
    (prev : ∀ x ∈ number v, ∀ y ∈ p, ¬ x < y) :
    Run (keys h r) (p.map letter) (inventory v) v ↔ Greedy r p (number v) := by
  induction v generalizing p with
  | nil => exact Iff.rfl
  | cons a v ih =>
    let x := label a (v.count a)
    have av : Available x (number (a :: v)) := available_head (number_legal ok)
    obtain ⟨act,eq⟩ := (active_iff (a :: v) a _).mp av
    have spent : spend (inventory (a :: v)) [a] = inventory v := by
      funext z
      simp only [spend,inventory,List.count_cons]
      split <;> simp
    have next := ih ((List.sublist_cons_self a v).trans sub) (legal_cons.mp ok).2 (some x)
      (fun z hz y hy => by
        have e : x = y := by simpa using hy
        subst y
        exact (legal_cons.mp (number_legal ok)).1 z hz)
    rw [Run,spent,number,Greedy]
    apply and_congr _ next
    have cmp (b : α) (j : Nat) (bv : Available (label b j) (number (a :: v))) :
        (edge p (label b j) < edge p x ∨
          (edge p (label b j) = edge p x ∧ r (label b j) ≤ r x)) ↔
        (edge (p.map letter) b < edge (p.map letter) a ∨
          (edge (p.map letter) b = edge (p.map letter) a ∧
          Leads (keys h r) (inventory (a :: v)) a b)) := by
      rw [incoming p _ (prev _ bv.1),incoming p _ (prev _ av.1),
        leads_iff s hd sub eq ((active_iff _ _ _).mp bv).2]
      rfl
    constructor
    · intro choice y by'
      obtain ⟨b,j,rfl⟩ := all_labels y
      exact (cmp b j by').mpr (choice.2 b ((active_iff _ _ _).mp by').1)
    · intro best
      refine ⟨act,fun b hb => ?_⟩
      let j := (a :: v).count b - 1
      have bv := (active_iff (a :: v) b j).mpr ⟨hb,by
        have pos := hb.1
        unfold inventory at pos; unfold j; omega⟩
      exact (cmp b j bv).mp (best _ bv)

/-- With sequential ranks and the actual depths, the compressed tests are
equivalent to following the very same rule at every labelled position. -/
theorem trace_iff (c : Code α) (ok : Legal (decode c))
    (s : Sequential r (number (decode c)) sig) (hd : Depth (depth h) (number (decode c))) :
    Tests (keys h r) none (fun a => tally a c) c ↔ Greedy r none (number (decode c)) := by
  have e : (fun a => (tally a c : Int)) = inventory (decode c) := by
    funext a; simp [inventory,tally_eq]
  rw [e,tests_iff _ _ (inventory (decode c)) c (fun _ => le_rfl)]
  exact run_iff s hd _ (.refl _) ok none (by simp)

/-- A successful trace with certified ranks and depths is a maximum. -/
theorem trace_maximum (c : Code α) {L : α → Nat} (ok : Fits L (decode c))
    (s : Sequential r (number (decode c)) sig) (hd : Depth (depth h) (number (decode c)))
    (test : Tests (keys h r) none (fun a => tally a c) c)
    (v : List α) (hv : Fits L v) : jumps v ≤ scan none c := by
  have e : v.Perm (decode c) := List.perm_iff_count.mpr fun a => (hv.2 a).trans (ok.2 a).symm
  have best := lex_maximum s none (number_legal ok.1) (number_nodup _)
    ((trace_iff c ok.1 s hd).mp test) _ (number_legal hv.1) (number_perm e)
  have l := project_score (number_legal hv.1)
  have u := project_score (number_legal ok.1)
  rw [project_number] at l u
  rw [scan_eq,l]
  change _ ≤ jumps (decode c)
  rw [u]
  exact best

end CompressedJump.Batch
