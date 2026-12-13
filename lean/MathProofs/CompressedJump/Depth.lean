import MathProofs.CompressedJump.Trace
import MathProofs.CompressedJump.Sequential

/-! # Quotient depths and existence of the exact greedy trace -/
namespace CompressedJump.Batch
open Priority
variable {α : Type*} [PartialOrder α]

/-- On the support, the offset is the largest offset plus chain length
of a strict successor, with value zero at a maximal type. -/
structure Offsets (L h : α → Nat) (w : List α) : Prop where
  above : ∀ a ∈ w, ∀ b ∈ w, a < b → h b + L b ≤ h a
  attains : ∀ a ∈ w, 0 < h a → ∃ b ∈ w, a < b ∧ h a = h b + L b

theorem offsets (L : α → Nat) (w : List α) (ok : Legal w) (nd : w.Nodup) :
    ∃ h, Offsets L h w := by
  classical
  induction w with
  | nil => exact ⟨fun _ => 0,by constructor <;> simp⟩
  | cons a v ih =>
    obtain ⟨free,ok⟩ := legal_cons.mp ok
    obtain ⟨abs,nd⟩ := List.nodup_cons.mp nd
    obtain ⟨h,prev⟩ := ih ok nd
    have step : ∃ m : Nat, (∀ b ∈ v, a < b → h b + L b ≤ m) ∧
        (0 < m → ∃ b ∈ v, a < b ∧ m = h b + L b) := by
      by_cases ex : ∃ b ∈ v, a < b
      · obtain ⟨b,hb,ab⟩ := ex
        obtain ⟨c,⟨hc,ac⟩,_,mx⟩ := highest v (fun x => h x + L x) (fun x => x ∈ v ∧ a < x)
          b ⟨hb,ab⟩
        exact ⟨_,fun x hx ax => mx x hx ⟨hx,ax⟩,fun _ => ⟨c,hc,ac,rfl⟩⟩
      · exact ⟨0,fun b hb ab => (ex ⟨b,hb,ab⟩).elim,by simp⟩
    obtain ⟨m,bound,tight⟩ := step
    let g := fun b => if b = a then m else h b
    have ga : g a = m := by simp [g]
    have eq (b) (hb : b ∈ v) : g b = h b := by
      simp [g,show b ≠ a from fun e => abs (e ▸ hb)]
    refine ⟨g,⟨?_,?_⟩⟩
    · intro x hx y hy lt
      have mem : y ∈ v := (List.mem_cons.mp hy).resolve_left
        (fun e => (available_head (legal_cons.mpr ⟨free,ok⟩)).2 x hx (e ▸ lt))
      rw [eq y mem]
      rcases List.mem_cons.mp hx with rfl | hx
      · rw [ga]; exact bound _ mem lt
      · rw [eq x hx]; exact prev.above x hx y mem lt
    · intro x hx pos
      have ex : ∃ b ∈ v, x < b ∧ g x = h b + L b := by
        rcases List.mem_cons.mp hx with rfl | hx
        · rw [ga] at pos ⊢; exact tight pos
        · rw [eq x hx] at pos ⊢; exact prev.attains x hx pos
      obtain ⟨b,hb,lt,e⟩ := ex
      exact ⟨b,List.mem_cons_of_mem _ hb,lt,by rw [eq b hb,e]⟩

variable [DecidableEq α] {w : List α} {h : α → Nat}

theorem Offsets.cover (o : Offsets (fun a => w.count a) h w)
    {a : α} (ha : a ∈ w) (pos : 0 < h a) :
    ∃ b, Covers w a b ∧ h a = h b + w.count b := by
  obtain ⟨b,hb,lt,e⟩ := o.attains _ ha pos
  refine ⟨b,⟨hb,lt,?_⟩,e⟩
  intro z hz az zb
  have := o.above _ ha _ hz az
  have := o.above _ hz _ hb zb
  have := List.count_pos_iff.mpr hz
  omega

theorem exists_offsets (w : List α) (ok : Legal w) :
    ∃ h, Offsets (fun a => w.count a) h w := by
  obtain ⟨h,o⟩ := offsets (fun a => w.count a) w.dedup (ok.sub (List.dedup_sublist _))
    (List.nodup_dedup _)
  refine ⟨h,⟨?_,?_⟩⟩
  · simpa only [List.mem_dedup] using o.above
  · simpa only [List.mem_dedup] using o.attains

theorem Offsets.drop (o : Offsets (fun a => w.count a) h w)
    (x) (hx : x ∈ number w) (y) (hy : y ∈ number w) (lt : x < y) :
    Batch.depth h y < Batch.depth h x := by
  obtain ⟨a,i,rfl⟩ := all_labels x
  obtain ⟨b,j,rfl⟩ := all_labels y
  have hi := (mem_number _ _ _).mp hx
  have hj := (mem_number _ _ _).mp hy
  change h b + j < h a + i
  rcases Prod.Lex.lt_iff.mp lt with ab | ⟨e,ji⟩
  · have := o.above _ (List.count_pos_iff.mp (by omega : 0 < w.count a))
      _ (List.count_pos_iff.mp (by omega : 0 < w.count b)) ab
    omega
  · change a = b at e
    change j < i at ji
    subst b; omega

theorem Offsets.depth (o : Offsets (fun a => w.count a) h w) :
    Depth (Batch.depth h) (number w) := by
  refine ⟨fun x hx y hy => o.drop x hx y hy.1 hy.2.1,?_⟩
  intro x hx pos
  obtain ⟨a,i,rfl⟩ := all_labels x
  have hi := (mem_number _ _ _).mp hx
  cases i with
  | succ i => exact ⟨_,(chain_step w a i hi).1,rfl⟩
  | zero =>
    change 0 < h a + 0 at pos
    obtain ⟨b,hb,lt,e⟩ := o.attains _ (List.count_pos_iff.mp hi) (by omega)
    have cnt := List.count_pos_iff.mpr hb
    let y := label b (w.count b - 1)
    have mem : y ∈ number w := (mem_number _ _ _).mpr (by omega)
    have eq : Batch.depth h (label a 0) = Batch.depth h y + 1 := by
      change h a + 0 = h b + (w.count b - 1) + 1; omega
    refine ⟨y,⟨mem,Prod.Lex.lt_iff.mpr (.inl lt),?_⟩,eq⟩
    intro z hz az zy
    have := o.drop _ hx _ hz az
    have := o.drop _ hz _ mem zy
    omega

omit [DecidableEq α] in
theorem sequential_perm {u v : List α} {r : α → Nat} {sig : α → List Nat}
    (s : Sequential r u sig) (e : v.Perm u) : Sequential r v sig := by
  refine ⟨fun a ha b hb => s.inj a (e.subset ha) b (e.subset hb),
    fun a ha b hb => s.reverse a (e.subset ha) b (e.subset hb),
    fun a ha => s.sorted a (e.subset ha),?_,
    fun a ha b hb => s.lex a (e.subset ha) b (e.subset hb)⟩
  intro a ha i
  simpa only [Covers,e.mem_iff] using s.complete a (e.subset ha) i

omit [DecidableEq α] in
theorem unique_lift {u v : List (Label α)} (hu : Legal u) (hv : Legal v)
    (e : u.Perm v) (same : u.map letter = v.map letter) : u = v := by
  induction u generalizing v with
  | nil => exact e.symm.eq_nil.symm
  | cons x u ih =>
    cases v with
    | nil => simp at same
    | cons y v =>
      obtain ⟨xy,eq⟩ := List.cons.inj same
      have le : x ≤ y := Prod.Lex.le_iff'.mpr ⟨xy.le,fun h =>
        le_of_not_gt fun lt => (available_head hu).2 y (e.symm.subset (by simp))
          (Prod.Lex.lt_iff.mpr (.inr ⟨h.symm,lt⟩))⟩
      have yx : y ≤ x := Prod.Lex.le_iff'.mpr ⟨xy.ge,fun h =>
        le_of_not_gt fun lt => (available_head hv).2 x (e.subset (by simp))
          (Prod.Lex.lt_iff.mpr (.inr ⟨h.symm,lt⟩))⟩
      have := le_antisymm le yx
      subst y
      rw [ih (legal_cons.mp hu).2 (legal_cons.mp hv).2 e.cons_inv eq]

variable [DecidableLE α] [DecidableLE (Label α)]

/-- One set of quotient keys works for every proposed output. The
accepted language is nonempty and consists entirely of maxima.
This is a trace theorem, with no bound on the number of output factors. -/
theorem exact_traces {L : α → Nat} (w : List α) (ok : Fits L w) :
    ∃ h r sig, Offsets L h w ∧ Sequential r (number w) sig ∧
      (∃ u, Fits L u ∧ Greedy r none (number u)) ∧
      ∀ c : Code α, Fits L (decode c) →
        (Tests (keys h r) none (fun a => L a) c ↔ Greedy r none (number (decode c))) ∧
        (Tests (keys h r) none (fun a => L a) c →
          ∀ v, Fits L v → jumps v ≤ scan none c) := by
  obtain ⟨h,o⟩ := exists_offsets w ok.1
  obtain ⟨r,sig,s⟩ := exists_sequential _ (number_legal ok.1)
  have counts : (fun a => w.count a) = L := funext ok.2
  rw [counts] at o
  refine ⟨h,r,sig,o,s,?_,?_⟩
  · obtain ⟨v,ev,hv,gv⟩ := exists_greedy r none _ (number_legal ok.1)
    have e := ev.map letter
    rw [project_number] at e
    refine ⟨v.map letter,⟨project_legal hv,fun a => (e.count_eq a).trans (ok.2 a)⟩,?_⟩
    rw [unique_lift (number_legal (project_legal hv)) hv ((number_perm e).trans ev.symm)
      (project_number _)]
    exact gv
  · intro c hc
    have e : (decode c).Perm w :=
      List.perm_iff_count.mpr fun a => (hc.2 a).trans (ok.2 a).symm
    have sc := sequential_perm s (number_perm e)
    have oc : Offsets (fun a => (decode c).count a) h (decode c) := by
      rw [show (fun a => (decode c).count a) = L from funext hc.2]
      constructor
      · simpa only [e.mem_iff] using o.above
      · simpa only [e.mem_iff] using o.attains
    have tally_ok : (fun a => (tally a c : Int)) = (fun a => (L a : Int)) := by
      funext a; rw [tally_eq,hc.2]
    rw [← tally_ok]
    exact ⟨trace_iff c hc.1 sc oc.depth,trace_maximum c hc sc oc.depth⟩

end CompressedJump.Batch
