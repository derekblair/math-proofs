import MathProofs.ATSPCore.CellWord
import MathProofs.ATSPCore.MeteredWord

/-! Runs of the cell evaluator below the subset level: the shared table and the arguments of
a depth, depth 0, and the midpoints of one subset with their two calls of the depth below. -/
noncomputable section
namespace ATSPCore.Cells
open Finset Circuit
open scoped Classical

variable {V Q : Type} {b : ℕ}


/-! ### Simulation -/

section Sim
variable [DecidableEq V] [DecidableEq Q]

/-- The zero cell is clear and the table holds the packed prices. -/
structure Tabled (w : Word.Step V Q) (s : Store (WordCell V Q b)) : Prop where
  zero : s .zero = false
  table : ∀ x v y l, s (.table x v y l) = encodeStep b w x v y l

/-- The arguments of depth `j`. -/
structure Args (s : Store (WordCell V Q b)) (j : ℕ) (S : Finset V) (x y : Q) : Prop where
  mask : ∀ v, s (.mask j v) = decide (v ∈ S)
  src : ∀ q, s (.src j q) = decide (q = x)
  dst : ∀ q, s (.dst j q) = decide (q = y)

omit [DecidableEq V] [DecidableEq Q] in
lemma Tabled.keep {w : Word.Step V Q} {s s' : Store (WordCell V Q b)} (h : Tabled w s)
    (k : ∀ z, ¬ Low 0 z → s' z = s z) : Tabled w s' :=
  ⟨(k _ id).trans h.zero,fun x v y l => (k _ id).trans (h.table x v y l)⟩

omit [DecidableEq V] [DecidableEq Q] in
lemma Tabled.keep' {w : Word.Step V Q} {s s' : Store (WordCell V Q b)} (h : Tabled w s)
    {P : WordCell V Q b → Prop} (hz : ¬ P .zero) (ht : ∀ x v y l, ¬ P (.table x v y l))
    (k : ∀ z, ¬ P z → s' z = s z) : Tabled w s' :=
  ⟨(k _ hz).trans h.zero,fun x v y l => (k _ (ht x v y l)).trans (h.table x v y l)⟩

lemma Args.keep {s s' : Store (WordCell V Q b)} {j : ℕ} {S : Finset V} {x y : Q}
    (h : Args s j S x y) {P : WordCell V Q b → Prop} (hm : ∀ v, ¬ P (.mask j v))
    (hs : ∀ q, ¬ P (.src j q)) (hd : ∀ q, ¬ P (.dst j q)) (k : ∀ z, ¬ P z → s' z = s z) :
    Args s' j S x y :=
  ⟨fun v => (k _ (hm v)).trans (h.mask v),fun q => (k _ (hs q)).trans (h.src q),
    fun q => (k _ (hd q)).trans (h.dst q)⟩

variable [Fintype V] [Fintype Q]
variable (ov : Emit.Order V) (oq : Emit.Order Q) (c : Arithmetic b) (n : ℕ)
variable {w : Word.Step V Q} {M : ℤ}

/-- Selecting a price takes one pass over the start row per column and lane, and one
pass over the end row per lane. -/
def fetchFee (R b : ℕ) := (R+1)*(b+2)*(2*R+1)

omit [Fintype V] in
lemma fetch_run {x y : Q} (v : V) (s : Store (WordCell V Q b)) (ht : Tabled w s)
    (hx : ∀ q, s (.src 0 q) = decide (q = x)) (hy : ∀ q, s (.dst 0 q) = decide (q = y)) :
    ∃ s' u, Runs (fetchCmd oq v) s s' u ∧ u ≤ fetchFee oq.items.length b ∧
      (∀ l, s' (.op l) = packed b (w x v y) l) ∧
      ∀ z, (∀ y l, z ≠ .row y l) → (∀ l, z ≠ .op l) → z ≠ .t → s' z = s z := by
  have inj₁ : Function.Injective fun p : Q × Circuit.Lane b => (WordCell.row (V := V) p.1 p.2) := by
    rintro ⟨q,l⟩ ⟨q',l'⟩ e
    simp only [WordCell.row.injEq] at e
    rw [e.1,e.2]
  have inj₂ : Function.Injective fun l : Circuit.Lane b => (WordCell.op (V := V) (Q := Q) l) := by
    intro l l' e
    simpa only [WordCell.op.injEq] using e
  -- the column blocks
  obtain ⟨s₁,u₁,r₁,b₁,v₁,k₁⟩ := each_set (l := oq.items ×ˢ lanes b)
    (fun p => orPairs (.row p.1 p.2) oq.items (.src 0) (fun x => .table x v p.1 p.2) .t)
    (fun p => .row p.1 p.2) (fun p => packed b (w x v p.1) p.2) (k := 2*oq.items.length+1)
    (fun z => (∃ q, z = .src 0 q) ∨ ∃ x v y l, z = .table x v y l) (fun z => z = .t)
    ((List.Nodup.product oq.nodup (lanes_nodup b)).map inj₁)
    (fun z hz => by rcases hz with ⟨q,rfl⟩|⟨x,v,y,l,rfl⟩ <;> simp)
    (fun p _ => by simp) s
    (fun p _ s' hs' => by
      obtain ⟨s'',r,val,keep⟩ := orPairs_run (acc := WordCell.row p.1 p.2) (t := .t) oq.items
        (a := WordCell.src 0) (d := fun x => WordCell.table x v p.1 p.2) (by simp)
        (fun _ => by simp) (fun _ => by simp) s'
      refine ⟨s'',_,r,le_rfl,?_,fun z h₁ h₂ => keep z h₁ h₂⟩
      rw [val]
      have e (q : Q) : (s' (.src 0 q) && s' (.table q v p.1 p.2)) =
          (decide (q = x) && packed b (w q v p.1) p.2) := by
        rw [hs' _ (.inl ⟨q,rfl⟩),hs' _ (.inr ⟨q,v,p.1,p.2,rfl⟩),hx,ht.table]
        rfl
      rw [any_eq_of fun q _ => e q,any_pick (oq.full x)])
    s fun _ _ => rfl
  -- the entries
  obtain ⟨s₂,u₂,r₂,b₂,v₂,k₂⟩ := each_set (l := lanes b)
    (fun l => orPairs (.op l) oq.items (.dst 0) (fun y => .row y l) .t)
    (fun l => .op l) (fun l => packed b (w x v y) l) (k := 2*oq.items.length+1)
    (fun z => (∃ q, z = .dst 0 q) ∨ ∃ y l, z = .row y l) (fun z => z = .t)
    ((lanes_nodup b).map inj₂)
    (fun z hz => by rcases hz with ⟨q,rfl⟩|⟨y,l,rfl⟩ <;> simp)
    (fun l _ => by simp) s₁
    (fun l _ s' hs' => by
      obtain ⟨s'',r,val,keep⟩ := orPairs_run (acc := WordCell.op l) (t := .t) oq.items
        (a := WordCell.dst 0) (d := fun y => WordCell.row y l) (by simp)
        (fun _ => by simp) (fun _ => by simp) s'
      refine ⟨s'',_,r,le_rfl,?_,fun z h₁ h₂ => keep z h₁ h₂⟩
      rw [val]
      have e (q : Q) : (s' (.dst 0 q) && s' (.row q l)) =
          (decide (q = y) && packed b (w x v q) l) := by
        rw [hs' _ (.inl ⟨q,rfl⟩),hs' _ (.inr ⟨q,l,rfl⟩),
          k₁ _ (fun p _ => by simp) (by simp),hy,
          v₁ (q,l) (List.mem_product.mpr ⟨oq.full q,mem_lanes l⟩)]
      rw [any_eq_of fun q _ => e q,any_pick (oq.full y)])
    s₁ fun _ _ => rfl
  refine ⟨s₂,u₁+u₂,r₁.seq r₂,?_,fun l => v₂ l (mem_lanes l),fun z hr ho ht => ?_⟩
  · rw [List.length_product,lanes_length] at b₁
    rw [lanes_length] at b₂
    unfold fetchFee
    nlinarith
  rw [k₂ z (fun l _ => ho l) ht,k₁ z (fun p _ => hr p.1 p.2) ht]

omit [DecidableEq V] [DecidableEq Q] [Fintype V] [Fintype Q] in
lemma better_safe {x y : Option ℤ} (hx : Safe b x) (hy : Safe b y) : Safe b (Word.better x y) := by
  rw [prefer_spec]
  split
  · exact hx
  exact hy

omit [DecidableEq V] [DecidableEq Q] [Fintype V] [Fintype Q] in
lemma price_safe (h : StepBound w M) (pos : 0 ≤ M) (width : (n:ℤ)*M < 2^b) (hn : 1 ≤ n)
    (x : Q) (v : V) (y : Q) : Safe b (w x v y) := by
  cases p : w x v y with
  | none => exact safe_zero b
  | some z =>
    have le : (1:ℤ) ≤ n := by exact_mod_cast hn
    exact safe_of_abs (((h _ _ _ _ p).trans (le_mul_of_one_le_left pos le)).trans_lt width)

omit [DecidableEq V] [DecidableEq Q] [Fintype V] in
lemma solve_safe (h : StepBound w M) (pos : 0 ≤ M) (width : (n:ℤ)*M < 2^b) {j : ℕ}
    {S : Finset V} (size : S.card ≤ n) (levels : S.card ≤ 2^j) (x y : Q) :
    Safe b (Word.solve w j S x y) := by
  rw [← Stream.word_eq]
  cases p : Stream.word w j S x y with
  | none => exact safe_zero b
  | some z =>
    apply safe_of_abs
    have bound := word_bound h levels p
    have : (S.card : ℤ) * M ≤ n * M := mul_le_mul_of_nonneg_right (by exact_mod_cast size) pos
    linarith

omit [DecidableEq Q] [Fintype V] [Fintype Q] in
lemma le_scan (S : Finset V) (f : V → Option ℤ) (c : ℤ) : ∀ (l : List V) (r : Option ℤ),
    Word.Le (l.foldl (fun r v => if v ∈ S then Word.better r (f v) else r) r) c ↔
      Word.Le r c ∨ ∃ v ∈ l, v ∈ S ∧ Word.Le (f v) c
  | [], r => by simp
  | v::l, r => by
    rw [List.foldl_cons,le_scan S f c l]
    by_cases hv : v ∈ S
    · rw [ite_eq_left hv,Word.le_better]
      constructor
      · rintro ((h|h)|⟨u,hu,hs,h⟩)
        · exact .inl h
        · exact .inr ⟨v,List.mem_cons_self ..,hv,h⟩
        exact .inr ⟨u,List.mem_cons_of_mem _ hu,hs,h⟩
      rintro (h|⟨u,hu,hs,h⟩)
      · exact .inl (.inl h)
      rcases List.mem_cons.mp hu with rfl|hu
      · exact .inl (.inr h)
      exact .inr ⟨u,hu,hs,h⟩
    rw [ite_eq_right hv]
    constructor
    · rintro (h|⟨u,hu,hs,h⟩)
      · exact .inl h
      exact .inr ⟨u,List.mem_cons_of_mem _ hu,hs,h⟩
    rintro (h|⟨u,hu,hs,h⟩)
    · exact .inl h
    rcases List.mem_cons.mp hu with rfl|hu
    · exact absurd hs hv
    exact .inr ⟨u,hu,hs,h⟩

omit [DecidableEq V] [DecidableEq Q] [Fintype V] [Fintype Q] in
lemma packed_lit (p : Prop) [Decidable p] (l : Circuit.Lane b) :
    packed b (if p then some 0 else none) l = (if l = none then decide p else false) := by
  cases l with
  | none => by_cases hp : p <;> simp [packed,hp]
  | some i => by_cases hp : p <;> simp [packed,hp,digit_zero]

omit [DecidableEq V] [DecidableEq Q] [Fintype V] [Fintype Q] in
lemma unit_wiring {x y : Circuit.Lane b → WordCell V Q b} (hx : ∀ l t, x l ≠ .reg t)
    (hy : ∀ l t, y l ≠ .reg t) : Wiring (.zero : WordCell V Q b) (Sum.elim x y) .reg :=
  ⟨fun _ => by simp,fun t i => by
    cases i with
    | inl l => exact (hx l t).symm
    | inr l => exact (hy l t).symm,fun _ _ e => by simpa using e⟩

omit [Fintype V] [Fintype Q] in
/-- `res j := min (res j, x)` for packed operands in range. -/
lemma min_run {j : ℕ} {x out : Circuit.Lane b → WordCell V Q b} (xr : ∀ l t, x l ≠ .reg t)
    (oi : ∀ l l', out l = out l' → l = l') (oreg : ∀ l t, out l ≠ .reg t)
    (oz : ∀ l, out l ≠ .zero) (ox : ∀ l l', out l ≠ .res j l') (oy : ∀ l l', out l ≠ x l')
    {p q : Option ℤ} (hp : Safe b p) (hq : Safe b q) (s : Store (WordCell V Q b))
    (h0 : s .zero = false) (sp : ∀ l, s (.res j l) = packed b p l)
    (sq : ∀ l, s (x l) = packed b q l) :
    ∃ s' u, Runs (minCmd c j x out) s s' u ∧ u ≤ scalarGates b + 2*(b+2) ∧
      (∀ l, s' (.res j l) = packed b (Word.better p q) l) ∧
      ∀ z, (∀ t, z ≠ .reg t) → (∀ l, z ≠ out l) → (∀ l, z ≠ .res j l) → s' z = s z := by
  obtain ⟨s₁,r₁,v₁,k₁⟩ := unit_run (unit_wiring (fun _ _ => by simp) xr) c.minima oi oreg oz ox oy hp hq s h0 sp sq
  obtain ⟨s₂,r₂,v₂,k₂⟩ := copyScalar_run (x := out) (out := WordCell.res j)
    (fun l l' e => by simpa using e) (fun l l' => (ox l' l).symm) s₁
  refine ⟨s₂,_,r₁.seq r₂,?_,fun l => by rw [v₂,v₁],fun z hr ho hs => ?_⟩
  · have := c.minSize
    omega
  rw [k₂ z fun l e => hs l e.symm,k₁ z (fun t _ e => hr t e.symm) fun l e => ho l e.symm]

omit [Fintype V] in
/-- The letters of the mask, scanned in order, fold their prices into the result. -/
lemma leaf_fold (h : StepBound w M) (pos : 0 ≤ M) (width : (n:ℤ)*M < 2^b) {S : Finset V}
    (hS : S.card ≤ n) {x y : Q} :
    ∀ (l : List V) (r : Option ℤ) (s : Store (WordCell V Q b)), Safe b r → Tabled w s →
      Args s 0 S x y → (∀ l', s (.res 0 l') = packed b r l') →
      ∃ s' u, Runs (each l fun v => .test (.mask 0 v) (.seq (fetchCmd oq v) (minCmd c 0 .op .tmp))
          .nop) s s' u ∧
        u ≤ l.length * (1 + fetchFee oq.items.length b + scalarGates b + 2*(b+2)) ∧
        (∀ l', s' (.res 0 l') =
          packed b (l.foldl (fun r v => if v ∈ S then Word.better r (w x v y) else r) r) l') ∧
        ∀ z, ¬ Low 0 z → s' z = s z
  | [], r, s, _, _, _, hr => ⟨s,0,.nop s,by simp,hr,fun _ _ => rfl⟩
  | v::l, r, s, sr, ht, ha, hr => by
    by_cases hv : v ∈ S
    · have n1 : 1 ≤ n := (card_pos.mpr ⟨v,hv⟩).trans_le hS
      obtain ⟨s₁,u₁,r₁,b₁,v₁,k₁⟩ := fetch_run oq v s ht ha.src ha.dst (w := w)
      have res₁ (l' : Circuit.Lane b) : s₁ (.res 0 l') = packed b r l' := by
        rw [k₁ _ (by simp) (by simp) (by simp),hr]
      obtain ⟨s₂,u₂,r₂,b₂,v₂,k₂⟩ := min_run c (j := 0) (x := WordCell.op) (out := WordCell.tmp)
        (by simp) (fun l l' e => by simpa using e) (by simp) (by simp) (by simp) (by simp) sr
        (price_safe n h pos width n1 x v y) s₁ (by rw [k₁ _ (by simp) (by simp) (by simp),ht.zero])
        res₁ v₁
      have keep (z : WordCell V Q b) (hz : ¬ Low 0 z) : s₂ z = s z := by
        rw [k₂ z (by rintro t rfl; simp [Low] at hz) (by rintro l rfl; simp [Low] at hz)
          (by rintro l rfl; simp [Low] at hz),
          k₁ z (by rintro q l rfl; simp [Low] at hz) (by rintro l rfl; simp [Low] at hz)
          (by rintro rfl; simp [Low] at hz)]
      obtain ⟨s',u',r',b',v',k'⟩ := leaf_fold h pos width hS l (Word.better r (w x v y)) s₂
        (better_safe sr (price_safe n h pos width n1 x v y)) (ht.keep keep)
        (ha.keep (P := Low 0) (by simp [Low]) (by simp [Low]) (by simp [Low]) keep) v₂
      have mv : s (.mask 0 v) = true := by rw [ha.mask]; simpa using hv
      refine ⟨s',_,(Runs.yes mv (r₁.seq r₂)).seq r',?_,?_,fun z hz => by rw [k' z hz,keep z hz]⟩
      · rw [List.length_cons,Nat.add_mul,Nat.one_mul]
        omega
      intro l'
      rw [v' l',List.foldl_cons,ite_eq_left hv]
    have mv : s (.mask 0 v) = false := by rw [ha.mask]; simpa using hv
    obtain ⟨s',u',r',b',v',k'⟩ := leaf_fold h pos width hS l r s sr ht ha hr
    refine ⟨s',_,(Runs.no mv (.nop s)).seq r',?_,?_,k'⟩
    · rw [List.length_cons,Nat.add_mul,Nat.one_mul]
      omega
    intro l'
    rw [v' l',List.foldl_cons,ite_eq_right hv]

/-- The steps of depth 0. -/
def leafFee (Nv Nq b : ℕ) :=
  Nv + 2*Nq + b + 5 + Nv*(1 + fetchFee Nq b + scalarGates b + 2*(b+2))

/-- Depth 0 computes the base case of the midpoint recursion. -/
theorem leaf_run (h : StepBound w M) (pos : 0 ≤ M) (width : (n:ℤ)*M < 2^b) {S : Finset V}
    (hS : S.card ≤ n) {x y : Q} (s : Store (WordCell V Q b)) (ht : Tabled w s)
    (ha : Args s 0 S x y) :
    ∃ s' u, Runs (leafCmd ov oq c) s s' u ∧ u ≤ leafFee ov.items.length oq.items.length b ∧
      (∀ l, s' (.res 0 l) = packed b (Word.solve w 0 S x y) l) ∧ ∀ z, ¬ Low 0 z → s' z = s z := by
  obtain ⟨s₁,r₁,v₁,k₁⟩ := run_orInto (WordCell.any : WordCell V Q b) ov.items (.mask 0)
    (fun _ _ => by simp) s
  obtain ⟨s₂,r₂,v₂,k₂⟩ := orPairs_run (acc := (WordCell.same : WordCell V Q b)) (t := .t)
    oq.items (a := WordCell.src 0) (d := WordCell.dst 0) (by simp) (fun _ => by simp)
    (fun _ => by simp) s₁
  obtain ⟨s₃,r₃,v₃,k₃⟩ := clearScalar_run (out := WordCell.res (V := V) (Q := Q) (b := b) 0)
    (fun l l' e => by simpa using e) s₂
  let s₄ := Function.update s₃ (.res 0 none) (!s₃ .any && s₃ .same)
  let lit : Option ℤ := if S = ∅ ∧ x = y then some 0 else none
  have any₃ : s₃ .any = !decide (S = ∅) := by
    rw [k₃ _ (by simp),k₂ _ (by simp) (by simp),v₁]
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true,ha.mask,decide_eq_true_eq,Bool.not_eq_true',
      decide_eq_false_iff_not,← ne_eq,← nonempty_iff_ne_empty]
    exact ⟨fun ⟨v,_,hv⟩ => ⟨v,hv⟩,fun ⟨v,hv⟩ => ⟨v,ov.full v,hv⟩⟩
  have same₃ : s₃ .same = decide (x = y) := by
    rw [k₃ _ (by simp),v₂]
    have e (q : Q) : (s₁ (.src 0 q) && s₁ (.dst 0 q)) = (decide (q = x) && decide (q = y)) := by
      rw [k₁ _ (by simp),k₁ _ (by simp),ha.src,ha.dst]
    rw [any_eq_of fun q _ => e q,any_pick (oq.full x)]
  have res₄ (l : Circuit.Lane b) : s₄ (.res 0 l) = packed b lit l := by
    simp only [lit]
    rw [packed_lit]
    cases l with
    | none =>
      simp only [s₄,Function.update_self,any₃,same₃,Bool.not_not,ite_true]
      simp
    | some i =>
      simp only [s₄]
      rw [Function.update_of_ne (by simp),v₃,packed_none]
      simp
  have keep₄ (z : WordCell V Q b) (hz : ¬ Low 0 z) : s₄ z = s z := by
    simp only [s₄]
    rw [Function.update_of_ne (by rintro rfl; simp [Low] at hz),
      k₃ z (by rintro l rfl; simp [Low] at hz),k₂ z (by rintro rfl; simp [Low] at hz)
      (by rintro rfl; simp [Low] at hz),k₁ z (by rintro rfl; simp [Low] at hz)]
  have sl : Safe b lit := by
    simp only [lit]
    split <;> exact safe_zero b
  obtain ⟨s',u',r',b',v',k'⟩ := leaf_fold oq c n h pos width hS ov.items lit s₄ sl
    (ht.keep keep₄) (ha.keep (P := Low 0) (by simp [Low]) (by simp [Low]) (by simp [Low]) keep₄)
    res₄
  refine ⟨s',_,r₁.seq (r₂.seq (r₃.seq ((Runs.gate _ _ _ _ s₃).seq r'))),?_,fun l => ?_,
    fun z hz => by rw [k' z hz,keep₄ z hz]⟩
  · unfold leafFee
    omega
  rw [v' l]
  congr 2
  apply Stream.ext_cost
  intro d
  rw [le_scan]
  by_cases e : S = ∅
  · subst e
    by_cases hxy : x = y <;> simp [lit,Word.solve,hxy]
  rw [Word.solve,ite_eq_right e,Word.le_best]
  simp only [lit,e,false_and,ite_false]
  constructor
  · rintro (⟨_,h,_⟩|⟨v,_,hv,hl⟩)
    · cases h
    exact ⟨v,hv,hl⟩
  rintro ⟨v,hv,hl⟩
  exact .inr ⟨v,ov.full v,hv,hl⟩

/-! ### One subset: the midpoints -/

/-- The argument cells of depth `j`. -/
def ArgW (j : ℕ) : WordCell V Q b → Prop
  | .mask i _ | .src i _ | .dst i _ => i = j
  | _ => False

/-- Cells that one midpoint of depth `j+1` may change. -/
def MidW (j : ℕ) : WordCell V Q b → Prop
  | .zero | .table .. => False
  | .reg _ | .op _ | .tmp _ | .row .. | .any | .same | .carry | .t | .u | .ok | .seen => True
  | .mask i _ | .src i _ | .dst i _ => i ≤ j
  | .sub i _ | .size i _ | .below i _ | .more i => i ≤ j
  | .res i _ | .first i _ | .wait i _ | .cur i _ | .go i => i ≤ j+1

omit [Fintype V] [Fintype Q] [DecidableEq V] [DecidableEq Q] in
lemma midW_of_low {j : ℕ} {z : WordCell V Q b} (h : Low j z) : MidW j z := by
  cases z <;> simp_all [Low,MidW] <;> omega

omit [Fintype V] [Fintype Q] [DecidableEq V] [DecidableEq Q] in
lemma midW_of_arg {j : ℕ} {z : WordCell V Q b} (h : ArgW j z) : MidW j z := by
  cases z <;> simp_all [ArgW,MidW]

/-- The evaluator of depth `j` computes the midpoint recursion within `T q` steps
on a mask of `q` letters. -/
def Evaluates (w : Word.Step V Q) (j : ℕ) (T : ℕ → ℕ) (p : Cmd (WordCell V Q b)) : Prop :=
  ∀ (S : Finset V) (x y : Q) (s : Store (WordCell V Q b)), Tabled w s → Args s j S x y →
    S.card ≤ n → S.card ≤ 2^j →
    ∃ s' u, Runs p s s' u ∧ u ≤ T S.card ∧
      (∀ l, s' (.res j l) = packed b (Word.solve w j S x y) l) ∧ ∀ z, ¬ Low j z → s' z = s z

omit [Fintype V] in
/-- The cursor marks the first pending midpoint. -/
lemma first_run {j : ℕ} {pre rest : List Q} {z₀ : Q} (e : pre ++ z₀ :: rest = oq.items)
    (s : Store (WordCell V Q b)) (hw : ∀ z, s (.wait j z) = decide (z ∈ z₀ :: rest)) :
    ∃ s', Runs (firstCmd oq j) s s' (2*oq.items.length+1) ∧
      (∀ u, s' (.cur j u) = decide (u = z₀)) ∧
      ∀ z, z ≠ .seen → (∀ q, z ≠ .cur j q) → s' z = s z := by
  have ndl : (pre ++ z₀ :: rest).Nodup := e ▸ oq.nodup
  let s₀ := Function.update s .seen false
  obtain ⟨s₁,r₁,-,c₁,k₁⟩ := each_first oq.items (fun z => WordCell.wait j z)
    (fun z => .cur j z) .seen oq.nodup (fun _ _ e => by simpa using e) (fun _ _ => by simp)
    (fun _ => by simp) (fun _ => by simp) s₀
  have run : Runs (firstCmd oq j) s s₁ (1 + 2*oq.items.length) := (run_put false _ s).seq r₁
  refine ⟨s₁,run.cast (by omega),fun u => ?_,fun z h₁ h₂ => ?_⟩
  · rw [c₁ u (oq.full u)]
    have hP : (fun x => s₀ (.wait j x)) = fun x => decide (x ∈ z₀ :: rest) := funext fun x => by
      simp only [s₀]
      rw [Function.update_of_ne (by simp),hw]
    rw [hP,show s₀ .seen = false from Function.update_self ..,← e,firstMark_head pre _ ndl]
    simp [eq_comm]
  rw [k₁ z h₁ fun q _ e => h₂ q e.symm]
  exact Function.update_of_ne h₁ ..

/-- Arguments of the left call. -/
lemma left_run {j : ℕ} (s : Store (WordCell V Q b)) {A : Finset V} {x z₀ : Q}
    (hA : ∀ v, s (.sub (j+1) v) = decide (v ∈ A)) (hx : ∀ q, s (.src (j+1) q) = decide (q = x))
    (hz : ∀ q, s (.cur (j+1) q) = decide (q = z₀)) :
    ∃ s', Runs (leftCmd ov oq j) s s' (ov.items.length + 2*oq.items.length) ∧
      Args s' j A x z₀ ∧ ∀ z, ¬ ArgW j z → s' z = s z := by
  obtain ⟨s₁,r₁,v₁,k₁⟩ := copy_row ov.nodup (fun v => WordCell.sub (j+1) v) (fun v => .mask j v)
    (fun _ _ e => by simpa using e) (fun _ _ => by simp) s
  obtain ⟨s₂,r₂,v₂,k₂⟩ := copy_row oq.nodup (fun q => WordCell.src (j+1) q) (fun q => .src j q)
    (fun _ _ e => by simpa using e) (fun _ _ => by simp) s₁
  obtain ⟨s₃,r₃,v₃,k₃⟩ := copy_row oq.nodup (fun q => WordCell.cur (j+1) q) (fun q => .dst j q)
    (fun _ _ e => by simpa using e) (fun _ _ => by simp) s₂
  refine ⟨s₃,(r₁.seq (r₂.seq r₃)).cast (by omega),⟨fun v => ?_,fun q => ?_,fun q => ?_⟩,
    fun z hz => ?_⟩
  · rw [k₃ _ (by simp),k₂ _ (by simp),v₁ v (ov.full v),hA]
  · rw [k₃ _ (by simp),v₂ q (oq.full q),k₁ _ (by simp),hx]
  · rw [v₃ q (oq.full q),k₂ _ (by simp),k₁ _ (by simp),hz]
  rw [k₃ z (by rintro q rfl; simp [ArgW] at hz),k₂ z (by rintro q rfl; simp [ArgW] at hz),
    k₁ z (by rintro v rfl; simp [ArgW] at hz)]

/-- Arguments of the right call. -/
lemma right_run {j : ℕ} (s : Store (WordCell V Q b)) {S A : Finset V} {z₀ y : Q}
    (hS : ∀ v, s (.mask (j+1) v) = decide (v ∈ S)) (hA : ∀ v, s (.sub (j+1) v) = decide (v ∈ A))
    (hz : ∀ q, s (.cur (j+1) q) = decide (q = z₀)) (hy : ∀ q, s (.dst (j+1) q) = decide (q = y)) :
    ∃ s', Runs (rightCmd ov oq j) s s' (ov.items.length + 2*oq.items.length) ∧
      Args s' j (S \ A) z₀ y ∧ ∀ z, ¬ ArgW j z → s' z = s z := by
  obtain ⟨s₁,r₁,v₁,k₁⟩ := gate_row ov.nodup (fun p q => p && !q) (fun v => WordCell.mask (j+1) v)
    (fun v => .sub (j+1) v) (fun v => .mask j v) (fun _ _ e => by simpa using e)
    (fun _ _ _ => by simp) (fun _ _ _ => by simp) s
  obtain ⟨s₂,r₂,v₂,k₂⟩ := copy_row oq.nodup (fun q => WordCell.cur (j+1) q) (fun q => .src j q)
    (fun _ _ e => by simpa using e) (fun _ _ => by simp) s₁
  obtain ⟨s₃,r₃,v₃,k₃⟩ := copy_row oq.nodup (fun q => WordCell.dst (j+1) q) (fun q => .dst j q)
    (fun _ _ e => by simpa using e) (fun _ _ => by simp) s₂
  refine ⟨s₃,(r₁.seq (r₂.seq r₃)).cast (by omega),⟨fun v => ?_,fun q => ?_,fun q => ?_⟩,
    fun z hz => ?_⟩
  · rw [k₃ _ (by simp),k₂ _ (by simp),v₁ v (ov.full v),hS,hA]
    by_cases h₁ : v ∈ S <;> by_cases h₂ : v ∈ A <;> simp [h₁,h₂]
  · rw [k₃ _ (by simp),v₂ q (oq.full q),k₁ _ (by simp),hz]
  · rw [v₃ q (oq.full q),k₂ _ (by simp),k₁ _ (by simp),hy]
  rw [k₃ z (by rintro q rfl; simp [ArgW] at hz),k₂ z (by rintro q rfl; simp [ArgW] at hz),
    k₁ z (by rintro v rfl; simp [ArgW] at hz)]

/-- The steps of one midpoint besides its two calls. -/
def stepFee (Nv Nq b : ℕ) := 2*Nv + 8*Nq + 2*scalarGates b + 4*(b+2) + 2

/-- One midpoint: the left call, the right call, their sum and the running minimum. -/
theorem mid_step (h : StepBound w M) (pos : 0 ≤ M) (width : (n:ℤ)*M < 2^b) {j : ℕ}
    {T : ℕ → ℕ} {child : Cmd (WordCell V Q b)} (hc : Evaluates n w j T child)
    {S A : Finset V} (hsub : A ⊆ S) (half : A.card = S.card/2) (hS : S.card ≤ n)
    (lev : S.card ≤ 2^(j+1)) {x y : Q} {r : Option ℤ} (sr : Safe b r)
    {pre rest : List Q} {z₀ : Q} (e : pre ++ z₀ :: rest = oq.items)
    (s : Store (WordCell V Q b)) (ht : Tabled w s) (ha : Args s (j+1) S x y)
    (hA : ∀ v, s (.sub (j+1) v) = decide (v ∈ A))
    (hw : ∀ z, s (.wait (j+1) z) = decide (z ∈ z₀ :: rest))
    (hr : ∀ l, s (.res (j+1) l) = packed b r l) :
    ∃ s' u, Runs (midStep ov oq c j child) s s' u ∧
      u ≤ stepFee ov.items.length oq.items.length b + T (S.card/2) + T (S.card - S.card/2) ∧
      (∀ z, s' (.wait (j+1) z) = decide (z ∈ rest)) ∧ s' (.go (j+1)) = decide (rest ≠ []) ∧
      (∀ l, s' (.res (j+1) l) = packed b (Word.better r
        (Word.combine (Word.solve w j A x z₀) (Word.solve w j (S \ A) z₀ y))) l) ∧
      ∀ z, ¬ MidW j z → s' z = s z := by
  have ndl : (z₀ :: rest).Nodup := (List.nodup_append.mp (e ▸ oq.nodup)).2.1
  have z₀r : z₀ ∉ rest := (List.nodup_cons.mp ndl).1
  have cA : A.card ≤ n := (card_le_card hsub).trans hS
  have cD : (S \ A).card = S.card - S.card/2 := by rw [card_sdiff_of_subset hsub,half]
  have lA : A.card ≤ 2^j := by rw [pow_succ] at lev; omega
  have lD : (S \ A).card ≤ 2^j := by rw [pow_succ] at lev; omega
  -- the cursor
  obtain ⟨s₁,r₁,c₁,k₁⟩ := first_run oq e s hw
  have f₁ (z : WordCell V Q b) (hz : ¬ MidW j z) : s₁ z = s z :=
    k₁ z (by rintro rfl; simp [MidW] at hz) (by rintro q rfl; simp [MidW] at hz)
  -- the left call
  obtain ⟨s₂,r₂,a₂,k₂⟩ := left_run ov oq s₁ (A := A) (x := x) (z₀ := z₀)
    (fun v => by rw [f₁ _ (by simp [MidW]),hA]) (fun q => by rw [f₁ _ (by simp [MidW]),ha.src])
    c₁
  have t₂ : Tabled w s₂ := ht.keep' (P := MidW j) (by simp [MidW]) (by simp [MidW])
    fun z hz => by rw [k₂ z fun h' => hz (midW_of_arg h'),f₁ z hz]
  obtain ⟨s₃,u₃,r₃,b₃,v₃,k₃⟩ := hc A x z₀ s₂ t₂ a₂ cA lA
  have f₃ (z : WordCell V Q b) (hz : ¬ MidW j z) : s₃ z = s z := by
    rw [k₃ z fun h' => hz (midW_of_low h'),k₂ z fun h' => hz (midW_of_arg h'),f₁ z hz]
  -- keep the left result
  obtain ⟨s₄,r₄,v₄,k₄⟩ := copyScalar_run (x := WordCell.res j) (out := WordCell.first (j+1))
    (fun l l' e => by simpa using e) (fun _ _ => by simp) s₃
  have f₄ (z : WordCell V Q b) (hz : ¬ MidW j z) : s₄ z = s z := by
    rw [k₄ z (by rintro l rfl; simp [MidW] at hz),f₃ z hz]
  have cur₄ (q : Q) : s₄ (.cur (j+1) q) = decide (q = z₀) := by
    rw [k₄ _ (by simp),k₃ _ (by simp [Low]),k₂ _ (by simp [ArgW]),c₁]
  -- the right call
  obtain ⟨s₅,r₅,a₅,k₅⟩ := right_run ov oq s₄ (S := S) (A := A) (z₀ := z₀) (y := y)
    (fun v => by rw [f₄ _ (by simp [MidW]),ha.mask]) (fun v => by rw [f₄ _ (by simp [MidW]),hA])
    cur₄ (fun q => by rw [f₄ _ (by simp [MidW]),ha.dst])
  have t₅ : Tabled w s₅ := ht.keep' (P := MidW j) (by simp [MidW]) (by simp [MidW])
    fun z hz => by rw [k₅ z fun h' => hz (midW_of_arg h'),f₄ z hz]
  obtain ⟨s₆,u₆,r₆,b₆,v₆,k₆⟩ := hc (S \ A) z₀ y s₅ t₅ a₅ (by omega) lD
  have f₆ (z : WordCell V Q b) (hz : ¬ MidW j z) : s₆ z = s z := by
    rw [k₆ z fun h' => hz (midW_of_low h'),k₅ z fun h' => hz (midW_of_arg h'),f₄ z hz]
  have first₆ (l : Circuit.Lane b) : s₆ (.first (j+1) l) = packed b (Word.solve w j A x z₀) l := by
    rw [k₆ _ (by simp [Low]),k₅ _ (by simp [ArgW]),v₄,v₃]
  -- the sum and the running minimum
  have safeA := solve_safe n h pos width cA lA x z₀ (w := w)
  have safeD := solve_safe n h pos width (by omega) lD z₀ y (w := w)
  obtain ⟨s₇,r₇,v₇,k₇⟩ := unit_run (unit_wiring (x := WordCell.first (j+1)) (y := WordCell.res j)
    (fun _ _ => by simp) (fun _ _ => by simp)) c.sums (out := WordCell.tmp)
    (fun l l' e => by simpa using e) (by simp) (by simp) (by simp) (by simp) safeA safeD s₆
    (by rw [f₆ _ (by simp [MidW]),ht.zero]) first₆ v₆
  have safeC := child_sum_safe h pos width (n := n) (by omega) lA lD x z₀ y
  obtain ⟨s₈,u₈,r₈,b₈,v₈,k₈⟩ := min_run c (j := j+1) (x := WordCell.tmp) (out := WordCell.op)
    (by simp) (fun l l' e => by simpa using e) (by simp) (by simp) (by simp) (by simp) sr safeC
    s₇ (by rw [k₇ _ (by simp) (by simp),f₆ _ (by simp [MidW]),ht.zero])
    (fun l => by rw [k₇ _ (by simp) (by simp),k₆ _ (by simp [Low]),k₅ _ (by simp [ArgW]),
      k₄ _ (by simp),k₃ _ (by simp [Low]),k₂ _ (by simp [ArgW]),k₁ _ (by simp) (by simp),hr])
    v₇
  -- retire the cursor
  obtain ⟨s₉,r₉,v₉,k₉⟩ := gate_row oq.nodup (fun p q => p && !q)
    (fun z => WordCell.wait (j+1) z) (fun z => .cur (j+1) z) (fun z => .wait (j+1) z)
    (fun _ _ e => by simpa using e) (fun _ _ ne => by simpa using ne) (fun _ _ _ => by simp) s₈
  have wait₉ (z : Q) : s₉ (.wait (j+1) z) = decide (z ∈ rest) := by
    rw [v₉ z (oq.full z),k₈ _ (by simp) (by simp) (by simp),k₇ _ (by simp) (by simp),
      k₆ _ (by simp [Low]),k₅ _ (by simp [ArgW]),k₄ _ (by simp),k₃ _ (by simp [Low]),
      k₂ _ (by simp [ArgW]),k₁ _ (by simp) (by simp),hw,k₈ _ (by simp) (by simp) (by simp),
      k₇ _ (by simp) (by simp),k₆ _ (by simp [Low]),k₅ _ (by simp [ArgW]),cur₄]
    by_cases hz : z = z₀
    · subst hz
      simp [z₀r]
    simp [hz]
  obtain ⟨s₁₀,r₁₀,v₁₀,k₁₀⟩ := run_orInto (WordCell.go (j+1) : WordCell V Q b) oq.items
    (fun z => .wait (j+1) z) (fun _ _ => by simp) s₉
  have run : Runs (midStep ov oq c j child) s s₁₀
      ((2*oq.items.length+1) + ((ov.items.length + 2*oq.items.length) + (u₃ + ((b+2) +
        ((ov.items.length + 2*oq.items.length) + (u₆ + ((c.plus.ops.length + (b+2)) +
          (u₈ + (oq.items.length + (oq.items.length+1)))))))))) :=
    r₁.seq (r₂.seq (r₃.seq (r₄.seq (r₅.seq (r₆.seq (r₇.seq (r₈.seq (r₉.seq r₁₀))))))))
  refine ⟨s₁₀,_,run,?_,fun z => ?_,?_,fun l => ?_,fun z hz => ?_⟩
  · have := c.addSize
    rw [half] at b₃
    rw [cD] at b₆
    unfold stepFee
    omega
  · rw [k₁₀ _ (by simp),wait₉]
  · rw [v₁₀]
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true,wait₉,decide_eq_true_eq,ne_eq]
    constructor
    · rintro ⟨z,_,hz⟩ rfl
      simp at hz
    intro hr
    obtain ⟨z,rest',rfl⟩ := List.exists_cons_of_ne_nil hr
    exact ⟨z,by rw [← e]; simp,List.mem_cons_self ..⟩
  · rw [k₁₀ _ (by simp),k₉ _ (by simp),v₈]
  rw [k₁₀ z (by rintro rfl; simp [MidW] at hz),k₉ z (by rintro q rfl; simp [MidW] at hz),
    k₈ z (by rintro t rfl; simp [MidW] at hz) (by rintro l rfl; simp [MidW] at hz)
      (by rintro l rfl; simp [MidW] at hz),
    k₇ z (by rintro t _ rfl; simp [MidW] at hz) (by rintro l rfl; simp [MidW] at hz),f₆ z hz]

omit [DecidableEq Q] [Fintype Q] in
/-- A running minimum over a list. -/
lemma le_fold (g : Q → Option ℤ) (d : ℤ) : ∀ (l : List Q) (r : Option ℤ),
    Word.Le (l.foldl (fun r z => Word.better r (g z)) r) d ↔
      Word.Le r d ∨ ∃ z ∈ l, Word.Le (g z) d
  | [], r => by simp
  | z::l, r => by
    rw [List.foldl_cons,le_fold g d l,Word.le_better]
    constructor
    · rintro ((h|h)|⟨u,hu,h⟩)
      · exact .inl h
      · exact .inr ⟨z,List.mem_cons_self ..,h⟩
      exact .inr ⟨u,List.mem_cons_of_mem _ hu,h⟩
    rintro (h|⟨u,hu,h⟩)
    · exact .inl (.inl h)
    rcases List.mem_cons.mp hu with rfl|hu
    · exact .inl (.inr h)
    exact .inr ⟨u,hu,h⟩

omit [DecidableEq Q] [Fintype Q] in
lemma fold_safe {g : Q → Option ℤ} (hg : ∀ z, Safe b (g z)) :
    ∀ (l : List Q) {r : Option ℤ}, Safe b r →
      Safe b (l.foldl (fun r z => Word.better r (g z)) r)
  | [], _, hr => hr
  | z::l, _, hr => fold_safe hg l (better_safe hr (hg z))

/-- The steps of the midpoints of one subset. -/
def midFee (Nv Nq b : ℕ) (T : ℕ → ℕ) (q : ℕ) :=
  2*Nq + 2 + Nq*(stepFee Nv Nq b + T (q/2) + T (q - q/2) + 1)

/-- All midpoints of one subset fold their sums into the running minimum. -/
theorem mid_loop (h : StepBound w M) (pos : 0 ≤ M) (width : (n:ℤ)*M < 2^b) {j : ℕ}
    {T : ℕ → ℕ} {child : Cmd (WordCell V Q b)} (hc : Evaluates n w j T child)
    {S A : Finset V} (hsub : A ⊆ S) (half : A.card = S.card/2) (hS : S.card ≤ n)
    (lev : S.card ≤ 2^(j+1)) {x y : Q} {r : Option ℤ} (sr : Safe b r)
    (s : Store (WordCell V Q b)) (ht : Tabled w s) (ha : Args s (j+1) S x y)
    (hA : ∀ v, s (.sub (j+1) v) = decide (v ∈ A))
    (hr : ∀ l, s (.res (j+1) l) = packed b r l) :
    ∃ s' u, Runs (midLoop ov oq c j child) s s' u ∧
      u ≤ midFee ov.items.length oq.items.length b T S.card ∧
      (∀ l, s' (.res (j+1) l) = packed b (oq.items.foldl (fun r z => Word.better r
        (Word.combine (Word.solve w j A x z) (Word.solve w j (S \ A) z y))) r) l) ∧
      ∀ z, ¬ MidW j z → s' z = s z := by
  have cA : A.card ≤ n := (card_le_card hsub).trans hS
  have cS := card_le_card hsub
  have cD : (S \ A).card = S.card - S.card/2 := by rw [card_sdiff_of_subset hsub,half]
  have lA : A.card ≤ 2^j := by rw [pow_succ] at lev; omega
  have lD : (S \ A).card ≤ 2^j := by rw [pow_succ] at lev; omega
  have gs (z : Q) : Safe b (Word.combine (Word.solve w j A x z) (Word.solve w j (S \ A) z y)) :=
    child_sum_safe h pos width (n := n) (by omega) lA lD x z y
  obtain ⟨s₁,r₁,v₁,k₁⟩ := put_row oq.nodup true (fun z => WordCell.wait (j+1) z)
    (fun _ _ e => by simpa using e) s
  have w₁ (z : Q) : s₁ (.wait (j+1) z) = true := v₁ z (oq.full z)
  obtain ⟨s₂,r₂,v₂,k₂⟩ := run_orInto (WordCell.go (j+1) : WordCell V Q b) oq.items
    (fun z => .wait (j+1) z) (fun _ _ => by simp) s₁
  have f₂ (z : WordCell V Q b) (hz : ¬ MidW j z) : s₂ z = s z := by
    rw [k₂ z (by rintro rfl; simp [MidW] at hz),k₁ z (by rintro q rfl; simp [MidW] at hz)]
  let P : ℕ → Store (WordCell V Q b) → Prop := fun k s' =>
    (∀ z, ¬ MidW j z → s' z = s z) ∧
    (∀ z, s' (.wait (j+1) z) = decide (z ∈ oq.items.drop k)) ∧
    s' (.go (j+1)) = decide (k < oq.items.length) ∧
    ∀ l, s' (.res (j+1) l) = packed b ((oq.items.take k).foldl (fun r z => Word.better r
      (Word.combine (Word.solve w j A x z) (Word.solve w j (S \ A) z y))) r) l
  have P₀ : P 0 s₂ := by
    refine ⟨f₂,fun z => ?_,?_,fun l => ?_⟩
    · rw [k₂ _ (by simp),w₁]
      simp [oq.full z]
    · rw [v₂]
      simp only [w₁]
      cases oq.items <;> simp
    · rw [k₂ _ (by simp),k₁ _ (by simp),hr]
      simp
  have pass : ∀ i < oq.items.length, ∀ s', P i s' → ∃ s'' t,
      Runs (midStep ov oq c j child) s' s'' t ∧ P (i+1) s'' ∧
        t ≤ stepFee ov.items.length oq.items.length b + T (S.card/2) + T (S.card - S.card/2) := by
    rintro i hi s' ⟨f,wt,-,rs⟩
    have e : oq.items.take i ++ oq.items[i] :: oq.items.drop (i+1) = oq.items := by
      rw [← List.drop_eq_getElem_cons hi,List.take_append_drop]
    obtain ⟨s'',u,run,bu,wt',go',rs',fr⟩ := mid_step ov oq c n h pos width hc hsub half hS lev
      (fold_safe gs _ sr) e s'
      (ht.keep' (P := MidW j) (by simp [MidW]) (by simp [MidW]) fun z hz => f z hz)
      (ha.keep (P := MidW j) (by simp [MidW]) (by simp [MidW]) (by simp [MidW])
        fun z hz => f z hz)
      (fun v => by rw [f _ (by simp [MidW]),hA])
      (fun z => by rw [wt,List.drop_eq_getElem_cons hi])
      rs
    refine ⟨s'',u,run,⟨fun z hz => by rw [fr z hz,f z hz],wt',?_,fun l => ?_⟩,bu⟩
    · rw [go']
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq,ne_eq,List.drop_eq_nil_iff]
      omega
    · rw [rs',List.take_succ_eq_append_getElem hi,List.foldl_append,List.foldl_cons,
        List.foldl_nil]
  obtain ⟨s₃,u₃,r₃,⟨f₃,-,-,v₃⟩,b₃⟩ := loop_passes oq.items.length P
    (fun _ => stepFee ov.items.length oq.items.length b + T (S.card/2) + T (S.card - S.card/2))
    (fun i hi s' hp => by rw [hp.2.2.1]; simpa using hi) (fun s' hp => by rw [hp.2.2.1]; simp)
    pass oq.items.length le_rfl s₂ P₀
  have run : Runs (midLoop ov oq c j child) s s₃ (oq.items.length + ((oq.items.length+1) + u₃)) :=
    r₁.seq (r₂.seq r₃)
  refine ⟨s₃,_,run,?_,fun l => by rw [v₃ l,List.take_length],f₃⟩
  rw [sum_const,card_range,smul_eq_mul] at b₃
  unfold midFee
  nlinarith

end Sim

end ATSPCore.Cells
