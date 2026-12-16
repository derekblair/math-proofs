import MathProofs.ATSPCore.CellWordEval
import MathProofs.ATSPCore.CellRename
import MathProofs.ATSPCore.Dispatch

/-! The fallback of the dispatch on cells. Its word has the current label as the state:
reading a label moves to it at the price of the arc. Unlike the packed word of `Fallback`,
this transition table does not depend on the guessed predecessor, so one table serves every
guess, and the hop word prices the same paths, hence gives the same optimum. On cells the
table is loaded once from the digits of the prices. For each predecessor the midpoint
evaluator prices the paths from the anchor through all other labels, the closing arc is
added and the least closed path is kept. Time, code and cells are bounded. -/
noncomputable section
namespace ATSPCore.Fallback
open Finset Word
open scoped Classical
variable {V : Type} [Fintype V] (w : V → V → ℤ)

/-- Read a label by stepping to it: the state is the current label. -/
def hop : Word.Step V V := fun x u z => if z = u then some (w x u) else none

omit [Fintype V] in
lemma hop_some {x u z : V} {i : ℤ} (h : hop w x u z = some i) : z = u ∧ i = w x u := by
  unfold hop at h
  split at h
  · exact ⟨by assumption,(Option.some.inj h).symm⟩
  contradiction

omit [Fintype V] in
/-- A nonempty hop run ends at its last label. -/
lemma hop_last {r : List V} {x y : V} {c : ℤ} (h : Word.Run (hop w) r x y c) (ne : r ≠ []) :
    y ∈ r := by
  induction r generalizing x c with
  | nil => exact absurd rfl ne
  | cons u r ih =>
    obtain ⟨z,i,j,hz,hr,rfl⟩ := h
    obtain ⟨rfl,rfl⟩ := hop_some w hz
    cases r with
    | nil =>
      obtain ⟨rfl,rfl⟩ := hr
      exact List.mem_cons_self ..
    | cons u' r' => exact List.mem_cons_of_mem _ (ih hr (List.cons_ne_nil _ _))

omit [Fintype V] in
lemma end_run {es : List V} {Q T : Finset V} {B : Finset (V × V)} {N : Network V Unit}
    (r : List V) (j : ℤ) :
    Word.Run (Packing.step N T B) r (Packing.endState es Q) (Packing.endState es Q) j ↔
      r = [] ∧ j = 0 := by
  cases r with
  | nil => simp [Word.Run]
  | cons u r =>
    simp only [Word.Run,reduceCtorEq,false_and,iff_false]
    rintro ⟨q,i,c,h,_⟩
    have : (Packing.endState es Q).val = [] := rfl
    simp [Packing.step,this] at h

omit [Fintype V] in
/-- From the state of one pending path at `x`, the packed word of the fallback cut with
sink `v` reads exactly the hop runs from `x` to `v`. -/
lemma run_hop {es : List V} {Q : Finset V} {a v : V} :
    ∀ (r : List V) (x : V) (q : Packing.State es Q) (c : ℤ), q.val = [(a,x)] → x ≠ v →
      r.Nodup → (∀ u ∈ r, u ∈ Q) →
      (Word.Run (Packing.step (direct w) {v} ∅) r q (Packing.endState es Q) c ↔
        Word.Run (hop w) r x v c)
  | [], x, q, c, hq, hx, _, _ => by
    simp only [Word.Run]
    constructor
    · rintro ⟨e,_⟩
      have := congrArg Subtype.val e
      rw [hq] at this
      cases this
    rintro ⟨rfl,_⟩
    exact absurd rfl hx
  | y::r, x, q, c, hq, hx, nd, mem => by
    obtain ⟨ny,nd'⟩ := List.nodup_cons.mp nd
    have hy : y ∈ Q := mem y (List.mem_cons_self ..)
    have mem' : ∀ u ∈ r, u ∈ Q := fun u hu => mem u (List.mem_cons_of_mem _ hu)
    have st (q' : Packing.State es Q) : Packing.step (direct w) {v} ∅ q y q' =
        if q'.val = (if y = v then [] else [(a,y)]) then some (w x y) else none := by
      unfold Packing.step
      rw [hq]
      simp [direct,Packing.Pair,Packing.advance]
    simp only [Word.Run]
    by_cases e : y = v
    · subst e
      constructor
      · rintro ⟨q',i,j,h,hr,rfl⟩
        rw [st,ite_eq_left rfl] at h
        split at h
        next hq' =>
          obtain rfl := Option.some.inj h
          have : q' = Packing.endState es Q := Subtype.ext hq'
          subst this
          obtain ⟨rfl,rfl⟩ := (end_run r j).mp hr
          exact ⟨y,w x y,0,by simp [hop],⟨rfl,rfl⟩,rfl⟩
        contradiction
      rintro ⟨z,i,j,h,hr,rfl⟩
      obtain ⟨rfl,rfl⟩ := hop_some w h
      have nil : r = [] := by
        by_contra ne
        exact ny (hop_last w hr ne)
      subst nil
      obtain ⟨-,rfl⟩ := hr
      refine ⟨Packing.endState es Q,w x z,0,?_,(end_run [] 0).mpr ⟨rfl,rfl⟩,rfl⟩
      rw [st]
      simp [Packing.endState]
    have adv : [(a,y)] ∈ Packing.states es Q := by
      have h := Packing.advance_mem (T := {v}) (show (a,x)::[] ∈ Packing.states es Q from hq ▸ q.2) hy
      simpa [Packing.advance,e] using h
    constructor
    · rintro ⟨q',i,j,h,hr,rfl⟩
      rw [st,ite_eq_right e] at h
      split at h
      next hq' =>
        obtain rfl := Option.some.inj h
        exact ⟨y,w x y,j,by simp [hop],(run_hop r y q' j hq' e nd' mem').mp hr,rfl⟩
      contradiction
    rintro ⟨z,i,j,h,hr,rfl⟩
    obtain ⟨rfl,rfl⟩ := hop_some w h
    let q' : Packing.State es Q := ⟨[(a,z)],adv⟩
    refine ⟨q',w x z,j,?_,(run_hop r z q' j rfl e nd' mem').mpr hr,rfl⟩
    rw [st,ite_eq_right e]
    simp [q']

omit [Fintype V] in
lemma cut_sinks {a v : V} (ne : v ≠ a) : (cut a v).sinks = {v} := by
  ext x
  simp only [Parts.sinks,cut,mem_sdiff,mem_singleton]
  constructor
  · exact fun h => h.1
  rintro rfl
  exact ⟨rfl,ne⟩

lemma cut_letters (a v : V) : (cut a v).letters = univ.erase a := by
  ext x
  simp [Parts.letters,cut]

/-- The hop word and the packed word of the fallback cut have the same feasible thresholds. -/
theorem hop_feasible {a v : V} (ne : v ≠ a) (d : ℤ) :
    Word.Feasible (Packing.step (direct w) (cut a v).sinks ∅) (cut a v).letters
        (Packing.beginState (cut a v).exits.toList (cut a v).letters)
        (Packing.endState (cut a v).exits.toList (cut a v).letters) d ↔
      Word.Feasible (hop w) (univ.erase a) a v d := by
  rw [cut_sinks ne]
  have begin : (Packing.beginState (cut a v).exits.toList (cut a v).letters).val = [(a,a)] := by
    change Packing.initial (cut a v).exits.toList = _
    rw [exits a v ne,toList_singleton]
    rfl
  have ord (l : List V) : Word.Order (cut a v).letters l ↔ Word.Order (univ.erase a) l := by
    rw [cut_letters]
  simp only [Word.Feasible]
  apply exists_congr
  intro l
  apply exists_congr
  intro c
  constructor
  · rintro ⟨o,r,le⟩
    exact ⟨(ord l).mp o,(run_hop w l a _ c begin ne.symm o.1 fun u hu => (o.2 u).mp hu).mp r,le⟩
  rintro ⟨o,r,le⟩
  have o' := (ord l).mpr o
  exact ⟨o',(run_hop w l a _ c begin ne.symm o'.1 fun u hu => (o'.2 u).mp hu).mpr r,le⟩

lemma erase_card_le (a : V) {k : ℕ} (hk : Fintype.card V - 1 ≤ 2^k) :
    (univ.erase a).card ≤ 2^k := by
  rw [card_erase_of_mem (mem_univ a),card_univ]
  exact hk

/-- At any depth that covers the other labels, the hop word prices the fallback path. -/
theorem path_hop {a v : V} (ne : v ≠ a) {k : ℕ} (hk : Fintype.card V - 1 ≤ 2^k) :
    Word.solve (hop w) k (univ.erase a) a v = path w a v := by
  apply Stream.ext_cost
  intro d
  have size : (cut a v).letters.card ≤ 2^(Nat.clog 2 (Fintype.card V)) := by
    rw [cut_letters,card_erase_of_mem (mem_univ a),card_univ]
    exact (Nat.sub_le _ 1).trans (Nat.le_pow_clog (by decide) _)
  rw [Word.correct _ _ _ _ _ _ (erase_card_le a hk),path,Stream.pathCost,Stream.word_eq,
    Word.correct _ _ _ _ _ _ size]
  exact (hop_feasible w ne d).symm

/-- The fallback with the hop word at depth `k`: close each path at its last label. -/
def hopSolve (a : V) (k : ℕ) :=
  best (univ.erase a) fun v => combine (some (w v a)) (Word.solve (hop w) k (univ.erase a) a v)

theorem hopSolve_eq {a : V} {k : ℕ} (hk : Fintype.card V - 1 ≤ 2^k) :
    hopSolve w a k = solve w a := by
  apply Stream.ext_cost
  intro d
  simp only [hopSolve,solve,le_best]
  apply exists_congr
  intro v
  apply and_congr_right
  intro hv
  rw [path_hop w (mem_erase.mp hv).1 hk]

/-- The hop fallback attains the optimum at every depth that covers the other labels. -/
theorem hop_minimum [Nontrivial V] (a : V) {k : ℕ} (hk : Fintype.card V - 1 ≤ 2^k) :
    Minimum w (hopSolve w a k) := by
  rw [hopSolve_eq w hk]
  exact optimum w a

/-- An optimum is unique. -/
lemma minimum_unique {x y : Option ℤ} (hx : Minimum w x) (hy : Minimum w y) : x = y := by
  obtain ⟨z₁,rfl,⟨σ₁,t₁,c₁⟩,l₁⟩ := hx
  obtain ⟨z₂,rfl,⟨σ₂,t₂,c₂⟩,l₂⟩ := hy
  have a := l₁ σ₂ t₂
  have b := l₂ σ₁ t₁
  rw [c₂] at a
  rw [c₁] at b
  rw [le_antisymm a b]

end ATSPCore.Fallback

end

/-! ### The fallback on cells

The table of the hop word is loaded once from the digits of the prices. For every label
`v` besides the anchor `a`, the evaluator prices the paths from `a` through all other
labels to `v`, the closing arc `(v,a)` is added, and the least closed path is kept. -/

namespace ATSPCore.Cells
open Finset Circuit

/-- The cells of the fallback: those of the evaluator for the hop word, the digits of the
prices, the packed closing price, the closed path, a scratch block and the least closed
path. -/
inductive FallCell (V : Type) (b e : ℕ)
  | word (z : WordCell V V e)
  | price (u v : V) (i : Fin (b+1))
  | close (l : Circuit.Lane e)
  | sum (l : Circuit.Lane e)
  | out (l : Circuit.Lane e)
  | best (l : Circuit.Lane e)
  deriving DecidableEq

variable {V : Type} {b e : ℕ}

/-- The digit that holds lane `i` of a price with `b+1` digits: the sign digit repeats. -/
def digitAt (b : ℕ) {e : ℕ} (i : Fin (e+1)) : Fin (b+1) :=
  ⟨min i.val b,Nat.lt_succ_of_le (min_le_right ..)⟩

/-- The cell read for lane `l` of the packed price of `(u,v)` when it is written into `c`.
The availability lane reads its own target. -/
def laneSrc (u v : V) (c : FallCell V b e) : Circuit.Lane e → FallCell V b e
  | none => c
  | some i => .price u v (digitAt b i)

/-- The gate of lane `l`: set the availability lane, copy a digit lane. -/
def laneGate : Circuit.Lane e → Bool → Bool → Bool
  | none => fun _ _ => true
  | some _ => fun p _ => p

section Program
variable [DecidableEq V]

/-- The source of the table entry `(x,u,z,l)`. -/
def tableSrc (p : V × V × V × Circuit.Lane e) : FallCell V b e :=
  if p.2.2.1 = p.2.1 then laneSrc p.1 p.2.1 (.word (.table p.1 p.2.1 p.2.2.1 p.2.2.2)) p.2.2.2
  else .word (.table p.1 p.2.1 p.2.2.1 p.2.2.2)

/-- The gate of the table entry `(x,u,z,l)`. -/
def tableGate (p : V × V × V × Circuit.Lane e) : Bool → Bool → Bool :=
  if p.2.2.1 = p.2.1 then laneGate p.2.2.2 else fun _ _ => false

variable [Fintype V] (ov : Emit.Order V) (c : Arithmetic e) (n : ℕ)

/-- The entries of the table, in the order of the labels and lanes. -/
def tableItems : List (V × V × V × Circuit.Lane e) := ov.items ×ˢ ov.items ×ˢ ov.items ×ˢ lanes e

omit [DecidableEq V] in
lemma length_tableItems : (tableItems (e := e) ov).length = Fintype.card V ^ 3 * (e+2) := by
  simp [tableItems,List.length_product,ov.count]
  ring

/-- The table of the hop word: the packed price of `(x,u)` on the steps that land on `u`,
and the absent value on the others. One gate per entry. -/
def tableCmd : Cmd (FallCell V b e) :=
  each (tableItems ov) fun p =>
    .gate (tableGate p) (tableSrc p) (tableSrc p) (.word (.table p.1 p.2.1 p.2.2.1 p.2.2.2))

omit [Fintype V] in
/-- Write the packed price of the closing arc `(v,a)`. -/
def closeCmd (v a : V) : Cmd (FallCell V b e) :=
  each (lanes e) fun l => .gate (laneGate l) (laneSrc v a (.close l) l) (laneSrc v a (.close l) l)
    (.close l)

/-- The arguments of depth `j`: the labels besides the anchor `a`, from `a` to `v`. -/
def argsCmd (j : ℕ) (a v : V) : Cmd (FallCell V b e) :=
  .seq (each ov.items fun u => .gate (fun _ _ => decide (u ≠ a)) (.word (.mask j u))
      (.word (.mask j u)) (.word (.mask j u)))
  (.seq (each ov.items fun q => .gate (fun _ _ => decide (q = a)) (.word (.src j q))
      (.word (.src j q)) (.word (.src j q)))
    (each ov.items fun q => .gate (fun _ _ => decide (q = v)) (.word (.dst j q))
      (.word (.dst j q)) (.word (.dst j q))))

omit [DecidableEq V] [Fintype V] in
/-- A unit on the zero cell and the registers of the evaluator. -/
def fallUnit (u : UnitNet e) (x y out : Circuit.Lane e → FallCell V b e) : Cmd (FallCell V b e) :=
  unitCmd (.word .zero) (fun t => .word (.reg t)) u x y out

/-- One guessed predecessor `v`: the cheapest path from the anchor through all other labels
to `v`, closed by the arc `(v,a)`, replaces the kept value if it is cheaper. -/
def guessCmd (j : ℕ) (a v : V) : Cmd (FallCell V b e) :=
  .seq (argsCmd ov j a v)
  (.seq ((evalCmd ov ov c n j).rename FallCell.word)
  (.seq (closeCmd v a)
  (.seq (fallUnit c.plus FallCell.close (fun l => .word (.res j l)) FallCell.sum)
  (.seq (fallUnit c.least FallCell.best FallCell.sum FallCell.out)
    (copyScalar FallCell.out FallCell.best)))))

/-- The fallback: load the table, then try every predecessor of the anchor `a`. -/
def fallCmd (j : ℕ) (a : V) : Cmd (FallCell V b e) :=
  .seq (tableCmd ov)
  (.seq (clearScalar FallCell.best)
    (each ov.items fun v => if v = a then .nop else guessCmd ov c n j a v))

end Program

/-! ### Simulation -/

noncomputable section
open scoped Classical

/-- The zero cell is clear and the price cells hold the digits of `w`. -/
structure Priced (w : V → V → ℤ) (s : Store (FallCell V b e)) : Prop where
  zero : s (.word .zero) = false
  price : ∀ u v i, s (.price u v i) = decide (Circuit.digit (w u v) i.val)

/-- Besides, the table holds the packed hop word. -/
structure Primed (w : V → V → ℤ) (s : Store (FallCell V b e)) : Prop extends Priced w s where
  table : ∀ x u z l, s (.word (.table x u z l)) = encodeStep e (Fallback.hop w) x u z l

lemma Priced.keep {w : V → V → ℤ} {s s' : Store (FallCell V b e)} (h : Priced w s)
    (k : ∀ z, (z = .word .zero ∨ ∃ u v i, z = .price u v i) → s' z = s z) : Priced w s' :=
  ⟨(k _ (.inl rfl)).trans h.zero,fun u v i => (k _ (.inr ⟨u,v,i,rfl⟩)).trans (h.price u v i)⟩

lemma Primed.keep {w : V → V → ℤ} {s s' : Store (FallCell V b e)} (h : Primed w s)
    (k : ∀ z, (z = .word .zero ∨ (∃ u v i, z = .price u v i) ∨
      ∃ x u y l, z = .word (.table x u y l)) → s' z = s z) : Primed w s' :=
  ⟨h.toPriced.keep fun z hz => k z (hz.elim .inl fun h => .inr (.inl h)),
    fun x u y l => (k _ (.inr (.inr ⟨x,u,y,l,rfl⟩))).trans (h.table x u y l)⟩

/-- A lane of a packed price read from its digits, the sign repeated. -/
lemma lane_value {z : ℤ} (hz : Circuit.fits z b) {u v : V} {t : FallCell V b e}
    (s : Store (FallCell V b e)) (hp : ∀ i, s (.price u v i) = decide (Circuit.digit z i.val))
    (l : Circuit.Lane e) :
    laneGate l (s (laneSrc u v t l)) (s (laneSrc u v t l)) = packed e (some z) l := by
  cases l with
  | none => rfl
  | some i =>
    simp only [laneGate,laneSrc,hp,packed,digitAt,Option.getD_some]
    apply decide_eq_decide.mpr
    rcases le_total i.val b with lo|hi
    · rw [min_eq_left lo]
    rw [min_eq_right hi]
    exact (sign hz le_rfl).trans (sign hz hi).symm

section Runs
variable [DecidableEq V] [Fintype V] (ov : Emit.Order V) (c : Arithmetic e)

/-- Loading the table takes one step per entry and writes only the table. -/
lemma table_run {w : V → V → ℤ} (hw : ∀ u v, Circuit.fits (w u v) b) (s : Store (FallCell V b e))
    (hp : Priced w s) :
    ∃ s', Runs (tableCmd ov) s s' (Fintype.card V ^ 3 * (e+2)) ∧ Primed w s' ∧
      ∀ z, (∀ x u y l, z ≠ .word (.table x u y l)) → s' z = s z := by
  have nd : (tableItems (e := e) ov).Nodup :=
    (ov.nodup).product ((ov.nodup).product ((ov.nodup).product (lanes_nodup e)))
  obtain ⟨s',r,v,k⟩ := each_gates (tableItems ov) (fun p => tableGate p) (fun p => tableSrc p)
    (fun p => tableSrc p) (fun p => FallCell.word (.table p.1 p.2.1 p.2.2.1 p.2.2.2)) nd
    (fun p _ q _ ne => by
      obtain ⟨x,u,y,l⟩ := p
      obtain ⟨x',u',y',l'⟩ := q
      refine ⟨fun h => ne (by simp_all),?_,?_⟩ <;>
      · simp only [tableSrc]
        split
        · rcases l' with _|i
          · simp only [laneSrc,ne_eq,FallCell.word.injEq,WordCell.table.injEq]
            grind
          simp [laneSrc]
        simp only [ne_eq,FallCell.word.injEq,WordCell.table.injEq]
        grind) s
  have len := length_tableItems (e := e) ov
  have far (z : FallCell V b e) (hz : ∀ x u y l, z ≠ .word (.table x u y l)) : s' z = s z :=
    k z fun p _ e => hz _ _ _ _ e.symm
  refine ⟨s',r.cast len,⟨hp.keep fun z hz => far z ?_,fun x u y l => ?_⟩,far⟩
  · rcases hz with rfl|⟨u,v,i,rfl⟩ <;> simp
  have mem : (x,u,y,l) ∈ tableItems (e := e) ov := by
    simp [tableItems,ov.full,mem_lanes]
  rw [v _ mem]
  simp only [tableGate,tableSrc,encodeStep,Fallback.hop]
  by_cases hy : y = u
  · subst hy
    simp only [ite_true]
    exact lane_value (hw x y) s (hp.price x y) l
  simp only [hy,ite_false]
  rw [packed_none]

omit [Fintype V] in
/-- Writing the closing price takes one step per lane and writes only its block. -/
lemma close_run {w : V → V → ℤ} (hw : ∀ u v, Circuit.fits (w u v) b) (v a : V)
    (s : Store (FallCell V b e)) (hp : Priced w s) :
    ∃ s', Runs (closeCmd v a) s s' (e+2) ∧ (∀ l, s' (.close l) = packed e (some (w v a)) l) ∧
      ∀ z, (∀ l, z ≠ .close l) → s' z = s z := by
  obtain ⟨s',r,val,k⟩ := each_gates (lanes e) (fun l => laneGate l)
    (fun l => laneSrc v a (.close l) l) (fun l => laneSrc v a (.close l) l)
    (fun l => (FallCell.close l : FallCell V b e)) (lanes_nodup e)
    (fun l _ l' _ ne => by
      refine ⟨fun h => ne (by simpa using h),?_,?_⟩ <;> cases l' <;> simp [laneSrc,ne])
    s
  refine ⟨s',r.cast (by simp),fun l => ?_,fun z hz => k z fun l _ e => hz l e.symm⟩
  rw [val l (mem_lanes l)]
  exact lane_value (hw v a) s (hp.price v a) l

/-- The arguments take one step per label and row. -/
lemma args_run (j : ℕ) (a v : V) (s : Store (FallCell V b e)) :
    ∃ s', Runs (argsCmd ov j a v) s s' (3 * Fintype.card V) ∧
      (∀ u, s' (.word (.mask j u)) = decide (u ≠ a)) ∧
      (∀ q, s' (.word (.src j q)) = decide (q = a)) ∧
      (∀ q, s' (.word (.dst j q)) = decide (q = v)) ∧
      ∀ z, (∀ u, z ≠ .word (.mask j u)) → (∀ q, z ≠ .word (.src j q)) →
        (∀ q, z ≠ .word (.dst j q)) → s' z = s z := by
  obtain ⟨s₁,r₁,v₁,k₁⟩ := each_gates ov.items (fun u _ _ => decide (u ≠ a))
    (fun u => (FallCell.word (.mask j u) : FallCell V b e)) (fun u => .word (.mask j u))
    (fun u => .word (.mask j u)) ov.nodup (fun _ _ _ _ ne => by simp [ne]) s
  obtain ⟨s₂,r₂,v₂,k₂⟩ := each_gates ov.items (fun q _ _ => decide (q = a))
    (fun q => (FallCell.word (.src j q) : FallCell V b e)) (fun q => .word (.src j q))
    (fun q => .word (.src j q)) ov.nodup (fun _ _ _ _ ne => by simp [ne]) s₁
  obtain ⟨s₃,r₃,v₃,k₃⟩ := each_gates ov.items (fun q _ _ => decide (q = v))
    (fun q => (FallCell.word (.dst j q) : FallCell V b e)) (fun q => .word (.dst j q))
    (fun q => .word (.dst j q)) ov.nodup (fun _ _ _ _ ne => by simp [ne]) s₂
  refine ⟨s₃,(r₁.seq (r₂.seq r₃)).cast (by rw [ov.count]; ring),fun u => ?_,fun q => ?_,
    fun q => v₃ q (ov.full q),fun z h₁ h₂ h₃ => ?_⟩
  · rw [k₃ _ (by simp),k₂ _ (by simp),v₁ u (ov.full u)]
  · rw [k₃ _ (by simp),v₂ q (ov.full q)]
  rw [k₃ z fun q _ e => h₃ q e.symm,k₂ z fun q _ e => h₂ q e.symm,k₁ z fun u _ e => h₁ u e.symm]

/-- The labels besides the anchor fit the levels of depth `j`. -/
lemma erase_le (a : V) {j : ℕ} (hj : Fintype.card V - 1 ≤ 2^j) : (univ.erase a).card ≤ 2^j := by
  rw [card_erase_of_mem (mem_univ a),card_univ]
  exact hj

omit [DecidableEq V] [Fintype V] in
/-- The hop word of prices in range moves by at most `2^b` per label. -/
lemma hop_bound {w : V → V → ℤ} (hw : ∀ u v, Circuit.fits (w u v) b) :
    StepBound (Fallback.hop w) (2^b) := by
  intro x u z i h
  obtain ⟨-,rfl⟩ := Fallback.hop_some w h
  exact abs_le.mpr ⟨(hw x u).1,(hw x u).2.le⟩

/-- A path closed by its arc back to the anchor stays in range. -/
lemma closed_safe {w : V → V → ℤ} (hw : ∀ u v, Circuit.fits (w u v) b)
    (width : (Fintype.card V : ℤ) * 2^b < 2^e) {j : ℕ} (hj : Fintype.card V - 1 ≤ 2^j)
    (a v : V) :
    Safe e (Word.combine (some (w v a)) (Word.solve (Fallback.hop w) j (univ.erase a) a v)) := by
  rw [← Stream.word_eq]
  cases p : Stream.word (Fallback.hop w) j (univ.erase a) a v with
  | none => exact safe_zero e
  | some z =>
    apply safe_of_abs (z := w v a + z)
    have hz := word_bound (hop_bound hw) (erase_le a hj) p
    have pos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨a⟩
    have hc : ((univ.erase a).card : ℤ) + 1 = Fintype.card V := by
      rw [card_erase_of_mem (mem_univ a),card_univ]
      push_cast [pos]
      ring
    have hv : |w v a| ≤ 2^b := abs_le.mpr ⟨(hw v a).1,(hw v a).2.le⟩
    calc |w v a + z| ≤ |w v a| + |z| := abs_add_le _ _
      _ ≤ 2^b + (univ.erase a).card * 2^b := add_le_add hv hz
      _ = Fintype.card V * 2^b := by rw [← hc]; ring
      _ < 2^e := width

/-- The steps of one guessed predecessor. -/
def guessFee (Nv e j : ℕ) := 3*Nv + cellTime Nv Nv e Nv j (Nv-1) + 2*scalarGates e + 4*(e+2)

/-- One guess: the evaluator prices the paths from the anchor to `v`, the closing arc is
added, and the least closed path so far is kept. The table, the zero cell and the prices
are unchanged. -/
theorem guess_run {w : V → V → ℤ} (hw : ∀ u v, Circuit.fits (w u v) b)
    (width : (Fintype.card V : ℤ) * 2^b < 2^e) {j : ℕ} (hj : Fintype.card V - 1 ≤ 2^j)
    {a v : V} {r : Option ℤ} (sr : Safe e r) (s : Store (FallCell V b e)) (hs : Primed w s)
    (hb : ∀ l, s (.best l) = packed e r l) :
    ∃ s' u, Runs (guessCmd ov c (Fintype.card V) j a v) s s' u ∧
      u ≤ guessFee (Fintype.card V) e j ∧ Primed w s' ∧
      ∀ l, s' (.best l) = packed e (Word.better r (Word.combine (some (w v a))
        (Word.solve (Fallback.hop w) j (univ.erase a) a v))) l := by
  have pos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨a⟩
  -- the arguments of depth `j`
  obtain ⟨s₁,r₁,m₁,a₁,d₁,k₁⟩ := args_run ov j a v s
  have far₁ (z : WordCell V V e) (hz : ¬ ArgW j z) : s₁ (.word z) = s (.word z) :=
    k₁ _ (fun u h => hz (by cases h; rfl)) (fun q h => hz (by cases h; rfl))
      (fun q h => hz (by cases h; rfl))
  -- the evaluator on the word cells
  let t : Store (WordCell V V e) := fun z => s₁ (.word z)
  have tab : Tabled (Fallback.hop w) t :=
    ⟨(far₁ _ id).trans hs.zero,fun x u y l => (far₁ _ id).trans (hs.table x u y l)⟩
  have args : Args t j (univ.erase a) a v :=
    ⟨fun u => by simp only [t]; rw [m₁ u]; simp,a₁,d₁⟩
  obtain ⟨t',u₂,r₂,b₂,v₂,k₂⟩ := eval_sim ov ov c (Fintype.card V) (hop_bound hw)
    (by positivity) width j (univ.erase a) a v t tab args (card_le_univ _)
    (erase_le a hj)
  obtain ⟨s₂,r₂',e₂,f₂⟩ := Runs.rename (f := FallCell.word (b := b)) (fun _ _ h => by cases h; rfl)
    r₂ s₁ fun _ => rfl
  have pri₂ : Priced w s₂ := by
    refine hs.toPriced.keep fun z hz => ?_
    rcases hz with rfl|⟨u,v,i,rfl⟩
    · rw [e₂,k₂ _ id]
      exact far₁ _ id
    rw [f₂ _ (by simp),k₁ _ (by simp) (by simp) (by simp)]
  -- the closing price
  obtain ⟨s₃,r₃,v₃,k₃⟩ := close_run hw v a s₂ pri₂
  -- the closed path
  have wire (x y : Circuit.Lane e → FallCell V b e) (hx : ∀ l t, x l ≠ .word (.reg t))
      (hy : ∀ l t, y l ≠ .word (.reg t)) :
      Wiring (FallCell.word .zero) (Sum.elim x y) (fun t => FallCell.word (.reg t)) :=
    ⟨fun _ => by simp,fun t i => by
      cases i with
      | inl l => exact (hx l t).symm
      | inr l => exact (hy l t).symm,fun _ _ h => by simpa using h⟩
  have z₃ : s₃ (.word .zero) = false := by rw [k₃ _ (by simp)]; exact pri₂.zero
  have safeClose : Safe e (some (w v a)) := by
    apply safe_of_abs
    have h₁ : |w v a| ≤ 2^b := abs_le.mpr ⟨(hw v a).1,(hw v a).2.le⟩
    have h₂ : (2:ℤ)^b ≤ Fintype.card V * 2^b := le_mul_of_one_le_left (by positivity)
      (by exact_mod_cast pos)
    linarith
  have safeSolve := solve_safe (Fintype.card V) (hop_bound hw) (by positivity) width
    (card_le_univ (univ.erase a)) (erase_le a hj) a v
  obtain ⟨s₄,r₄,v₄,k₄⟩ := unit_run (out := FallCell.sum) (wire FallCell.close (fun l => .word (.res j l)) (by simp)
    (by simp)) c.sums (fun l l' h => by simpa using h) (by simp) (by simp) (by simp) (by simp)
    safeClose safeSolve s₃ z₃ v₃ (fun l => by rw [k₃ _ (by simp),e₂,v₂])
  -- the running minimum
  have best₄ (l : Circuit.Lane e) : s₄ (.best l) = packed e r l := by
    rw [k₄ _ (by simp) (by simp),k₃ _ (by simp),f₂ _ (by simp),k₁ _ (by simp) (by simp) (by simp),
      hb]
  obtain ⟨s₅,r₅,v₅,k₅⟩ := unit_run (out := FallCell.out) (wire FallCell.best FallCell.sum (by simp) (by simp)) c.minima
    (fun l l' h => by simpa using h) (by simp) (by simp) (by simp) (by simp) sr
    (closed_safe hw width hj a v) s₄ (by rw [k₄ _ (by simp) (by simp)]; exact z₃) best₄ v₄
  obtain ⟨s₆,r₆,v₆,k₆⟩ := copyScalar_run (x := FallCell.out (V := V) (b := b))
    (out := FallCell.best) (fun l l' h => by simpa using h) (by simp) s₅
  refine ⟨s₆,_,r₁.seq (r₂'.seq (r₃.seq (r₄.seq (r₅.seq r₆)))),?_,hs.keep fun z hz => ?_,
    fun l => by rw [v₆,v₅]⟩
  · have := c.addSize
    have := c.minSize
    have e₀ : (univ.erase a).card = Fintype.card V - 1 := by
      rw [card_erase_of_mem (mem_univ a),card_univ]
    rw [ov.count,e₀] at b₂
    unfold guessFee
    omega
  rcases hz with rfl|⟨u,v,i,rfl⟩|⟨x,u,y,l,rfl⟩
  · rw [k₆ _ (by simp),k₅ _ (by simp) (by simp),k₄ _ (by simp) (by simp),k₃ _ (by simp),e₂,
      k₂ _ id]
    exact k₁ _ (by simp) (by simp) (by simp)
  · rw [k₆ _ (by simp),k₅ _ (by simp) (by simp),k₄ _ (by simp) (by simp),k₃ _ (by simp),
      f₂ _ (by simp)]
    exact k₁ _ (by simp) (by simp) (by simp)
  rw [k₆ _ (by simp),k₅ _ (by simp) (by simp),k₄ _ (by simp) (by simp),k₃ _ (by simp),e₂,
    k₂ _ id]
  exact k₁ _ (by simp) (by simp) (by simp)

/-- The predecessors along a list, each guessed once; the anchor is skipped. -/
lemma guesses_run {w : V → V → ℤ} (hw : ∀ u v, Circuit.fits (w u v) b)
    (width : (Fintype.card V : ℤ) * 2^b < 2^e) {j : ℕ} (hj : Fintype.card V - 1 ≤ 2^j) (a : V) :
    ∀ (l : List V) (r : Option ℤ) (s : Store (FallCell V b e)), Safe e r → Primed w s →
      (∀ l', s (.best l') = packed e r l') →
      ∃ s' u, Runs (each l fun v => if v = a then .nop else guessCmd ov c (Fintype.card V) j a v)
          s s' u ∧ u ≤ l.length * guessFee (Fintype.card V) e j ∧ Primed w s' ∧
        ∀ l', s' (.best l') = packed e (l.foldl (fun r v => if v ∈ univ.erase a then
          Word.better r (Word.combine (some (w v a))
            (Word.solve (Fallback.hop w) j (univ.erase a) a v)) else r) r) l'
  | [], r, s, _, hs, hb => ⟨s,0,.nop s,by simp,hs,hb⟩
  | v::l, r, s, sr, hs, hb => by
    by_cases hv : v = a
    · obtain ⟨s',u,run,bd,rd,val⟩ := guesses_run hw width hj a l r s sr hs hb
      refine ⟨s',u,?_,?_,rd,fun l' => ?_⟩
      · rw [each_cons,ite_eq_left hv]
        exact ((Runs.nop s).seq run).cast (Nat.zero_add u)
      · rw [List.length_cons,Nat.add_mul,Nat.one_mul]
        omega
      rw [val l',List.foldl_cons,ite_eq_right (by simp [hv])]
    obtain ⟨s₁,u₁,r₁,b₁,d₁,v₁⟩ := guess_run ov c hw width hj (a := a) (v := v) sr s hs hb
    obtain ⟨s',u',r',b',d',v'⟩ := guesses_run hw width hj a l _ s₁
      (better_safe sr (closed_safe hw width hj a v)) d₁ v₁
    refine ⟨s',u₁+u',?_,?_,d',fun l' => ?_⟩
    · rw [each_cons,ite_eq_right hv]
      exact r₁.seq r'
    · rw [List.length_cons,Nat.add_mul,Nat.one_mul]
      omega
    rw [v' l',List.foldl_cons,ite_eq_left (by simp [hv])]

/-- The steps of the fallback. -/
def fallTime (Nv e j : ℕ) := Nv^3*(e+2) + (e+2) + Nv*guessFee Nv e j

/-- The fallback on cells writes the packed value of the hop fallback for the anchor `a`,
after loading the table once and trying every predecessor. The zero cell and the prices
are unchanged. -/
theorem fall_run {w : V → V → ℤ} (hw : ∀ u v, Circuit.fits (w u v) b)
    (width : (Fintype.card V : ℤ) * 2^b < 2^e) {j : ℕ} (hj : Fintype.card V - 1 ≤ 2^j) (a : V)
    (s : Store (FallCell V b e)) (hs : Priced w s) :
    ∃ s' u, Runs (fallCmd ov c (Fintype.card V) j a) s s' u ∧
      u ≤ fallTime (Fintype.card V) e j ∧ Priced w s' ∧
      ∀ l, s' (.best l) = packed e (Fallback.hopSolve w a j) l := by
  obtain ⟨s₁,r₁,d₁,k₁⟩ := table_run ov hw s hs
  obtain ⟨s₂,r₂,v₂,k₂⟩ := clearScalar_run (out := FallCell.best (V := V) (b := b))
    (fun l l' h => by simpa using h) s₁
  have d₂ : Primed w s₂ := d₁.keep fun z hz => k₂ z (by
    rintro l rfl
    rcases hz with h|⟨u,v,i,h⟩|⟨x,u,y,l,h⟩ <;> cases h)
  obtain ⟨s₃,u₃,r₃,b₃,d₃,v₃⟩ := guesses_run ov c hw width hj a ov.items none s₂ (safe_zero e) d₂ v₂
  refine ⟨s₃,_,r₁.seq (r₂.seq r₃),?_,d₃.toPriced,fun l => ?_⟩
  · rw [ov.count] at b₃
    unfold fallTime
    omega
  rw [v₃ l]
  congr 1
  apply Stream.ext_cost
  intro d
  rw [le_scan,Fallback.hopSolve,Word.le_best]
  constructor
  · rintro (⟨_,h,_⟩|⟨v,_,hv,h⟩)
    · cases h
    refine ⟨v,by simpa using hv,?_⟩
    convert h
  rintro ⟨v,hv,h⟩
  refine .inr ⟨v,ov.full v,by simpa using hv,?_⟩
  convert h

/-- The fallback attains the optimum when there are at least two labels. -/
theorem fall_optimum [Nontrivial V] {w : V → V → ℤ} (hw : ∀ u v, Circuit.fits (w u v) b)
    (width : (Fintype.card V : ℤ) * 2^b < 2^e) {j : ℕ} (hj : Fintype.card V - 1 ≤ 2^j) (a : V)
    (s : Store (FallCell V b e)) (hs : Priced w s) :
    ∃ s' u, Runs (fallCmd ov c (Fintype.card V) j a) s s' u ∧
      u ≤ fallTime (Fintype.card V) e j ∧ Priced w s' ∧ ∃ z,
        (∀ l, s' (.best l) = packed e (some z) l) ∧ Minimum w (some z) := by
  obtain ⟨s',u,r,bd,pr,v⟩ := fall_run ov c hw width hj a s hs
  obtain ⟨z,hz,m₁,m₂⟩ := Fallback.hop_minimum w a hj
  exact ⟨s',u,r,bd,pr,z,fun l => by rw [v l,hz],z,rfl,m₁,m₂⟩

end Runs

/-! ### Time against the call count, code and storage -/

/-- The time is the table plus, per predecessor, a polynomial and the cell time of the
evaluator, which is linear in the calls of the midpoint recursion. -/
theorem fall_time_pow {Nv e j : ℕ} (hv : 1 ≤ Nv) :
    fallTime Nv e j ≤ Nv^3*(e+2) + (e+2) + Nv*(3*Nv + 2*scalarGates e + 4*(e+2)) +
      Nv * (callFee Nv Nv e Nv * (4^(Nv-1) * (1+4*Nv)^j)) := by
  have h := cell_time_pow (b := e) (n := Nv) (Nv := Nv) (Nq := Nv) hv j (Nv-1) (Nat.sub_le _ 1)
  unfold fallTime guessFee
  nlinarith

/-- A width that holds every closed path: `n·2^b < 2^(b + ⌈log₂ n⌉ + 1)`. -/
lemma fall_width (n b : ℕ) : (n : ℤ) * 2^b < 2^(b + Nat.clog 2 n + 1) := by
  have h : (n : ℤ) ≤ 2^(Nat.clog 2 n) := by exact_mod_cast Nat.le_pow_clog (by decide) n
  calc (n : ℤ) * 2^b ≤ 2^(Nat.clog 2 n) * 2^b := mul_le_mul_of_nonneg_right h (by positivity)
    _ = 2^(b + Nat.clog 2 n) := by rw [← pow_add,Nat.add_comm]
    _ < 2^(b + Nat.clog 2 n + 1) := pow_lt_pow_right₀ (by norm_num) (by omega)

section Resources
variable [DecidableEq V] [Fintype V] (ov : Emit.Order V) (c : Arithmetic e) (n : ℕ)

/-- The code of one guess besides the evaluator. -/
def guessCode (Nv e : ℕ) := 6*Nv + 4*scalarGates e + 8*(e+2) + 20

/-- The code of the fallback: the table and one copy of the evaluator per label. -/
def fallCode (Nv e n j : ℕ) := 2*(Nv^3*(e+2)) + 2*(e+2) + 5 +
  Nv*(guessCode Nv e + 2^j*(leafSize Nv Nv e + nodeSize Nv Nv e n) + 1)

omit [DecidableEq V] [Fintype V] in
lemma size_close (v a : V) : (closeCmd v a : Cmd (FallCell V b e)).size = 2*(e+2)+1 := by
  simp only [closeCmd,size_each_gate,lanes_length]

lemma size_guess (j : ℕ) (a v : V) :
    (guessCmd ov c n j a v : Cmd (FallCell V b e)).size ≤
      guessCode ov.items.length e + 2^j*(leafSize ov.items.length ov.items.length e +
        nodeSize ov.items.length ov.items.length e n) := by
  have ev := size_eval ov ov c n j
  have := c.addSize
  have := c.minSize
  simp only [guessCmd,argsCmd,fallUnit,Cmd.size,size_each_gate,size_rename,size_close,size_unit,
    size_copyScalar]
  unfold guessCode
  omega

/-- The code of the fallback is the table plus one copy of the evaluator per label. -/
theorem fall_code (j : ℕ) (a : V) :
    (fallCmd ov c n j a : Cmd (FallCell V b e)).size ≤ fallCode (Fintype.card V) e n j := by
  have g := size_guess (b := b) ov c n j a
  have e₁ := size_each ov.items (fun v => if v = a then (Cmd.nop : Cmd (FallCell V b e))
    else guessCmd ov c n j a v)
    (k := guessCode ov.items.length e + 2^j*(leafSize ov.items.length ov.items.length e +
        nodeSize ov.items.length ov.items.length e n)) fun v _ => by
      split
      · simp only [Cmd.size]
        unfold guessCode
        omega
      exact g v
  simp only [fallCmd,tableCmd,Cmd.size,size_each_gate,size_clearScalar,length_tableItems]
  rw [ov.count] at e₁
  unfold fallCode
  omega

/-- Cells that the fallback of depth `j` may mention, with `R` registers. -/
def FallRoom (j R n : ℕ) : FallCell V b e → Prop
  | .word z => WordRoom j R n z
  | _ => True

/-- The fallback stays in the room of its depth. -/
lemma uses_fall (j : ℕ) (a : V) :
    (fallCmd ov c n j a : Cmd (FallCell V b e)).Uses (FallRoom j (scalarGates e) n) := by
  have add := c.addSize
  have least := c.minSize
  have table : (tableCmd ov : Cmd (FallCell V b e)).Uses (FallRoom j (scalarGates e) n) := by
    refine uses_each.mpr fun p _ => ⟨?_,?_,trivial⟩ <;>
    · simp only [tableSrc]
      split
      · cases p.2.2.2 <;> trivial
      trivial
  have unit (u : UnitNet e) (hu : u.ops.length ≤ scalarGates e)
      (x y out : Circuit.Lane e → FallCell V b e) (hx : ∀ l, FallRoom j (scalarGates e) n (x l))
      (hy : ∀ l, FallRoom j (scalarGates e) n (y l))
      (ho : ∀ l, FallRoom j (scalarGates e) n (out l)) :
      (fallUnit u x y out).Uses (FallRoom j (scalarGates e) n) :=
    uses_unit trivial (fun t ht => show t < scalarGates e by omega) hx hy ho
  have guess (v : V) : (guessCmd ov c n j a v : Cmd (FallCell V b e)).Uses
      (FallRoom j (scalarGates e) n) :=
    ⟨⟨uses_each.mpr fun _ _ => ⟨le_rfl,le_rfl,le_rfl⟩,uses_each.mpr fun _ _ =>
        ⟨le_rfl,le_rfl,le_rfl⟩,uses_each.mpr fun _ _ => ⟨le_rfl,le_rfl,le_rfl⟩⟩,
      uses_rename ((uses_eval ov ov c n le_rfl j le_rfl).mono fun _ h => h),
      uses_each.mpr fun l _ => by cases l <;> exact ⟨trivial,trivial,trivial⟩,
      unit c.plus add _ _ _ (fun _ => trivial) (fun _ => le_rfl) (fun _ => trivial),
      unit c.least least _ _ _ (fun _ => trivial) (fun _ => trivial) (fun _ => trivial),
      uses_copyScalar (fun _ => trivial) fun _ => trivial⟩
  exact ⟨table,uses_clearScalar (fun _ => trivial),uses_each.mpr fun v _ => by
    split
    · trivial
    exact guess v⟩

/-- The work cells of the fallback of depth `j`: those of the evaluator, the table and the
four scalar blocks. -/
def fallList (j R : ℕ) : List (FallCell V b e) :=
  (wordList ov ov n j R).map .word ++
    (tableItems ov).map (fun p => .word (.table p.1 p.2.1 p.2.2.1 p.2.2.2)) ++
    (lanes e).map .close ++ (lanes e).map .sum ++ (lanes e).map .out ++ (lanes e).map .best

lemma mem_fallList {j R : ℕ} {z : FallCell V b e} (h : FallRoom j R n z)
    (hz : ∀ u v i, z ≠ .price u v i) : z ∈ fallList ov n j R := by
  cases z with
  | word z =>
    by_cases ht : ∃ x u y l, z = .table x u y l
    · obtain ⟨x,u,y,l,rfl⟩ := ht
      simp [fallList,tableItems,ov.full,mem_lanes]
    have hz' : ∀ x u y l, z ≠ .table x u y l := fun x u y l e => ht ⟨x,u,y,l,e⟩
    simp only [fallList,List.mem_append,List.mem_map]
    exact .inl (.inl (.inl (.inl (.inl ⟨z,mem_wordList ov ov n h hz',rfl⟩))))
  | price u v i => exact absurd rfl (hz u v i)
  | close l => simp [fallList,mem_lanes]
  | sum l => simp [fallList,mem_lanes]
  | out l => simp [fallList,mem_lanes]
  | best l => simp [fallList,mem_lanes]

/-- The cells of the fallback besides the prices. -/
def fallCells (Nv e n j : ℕ) := wordCells Nv Nv e n j + Nv^3*(e+2) + 4*(e+2)

omit [DecidableEq V] in
lemma length_fallList (j : ℕ) :
    (fallList (b := b) (e := e) ov n j (scalarGates e)).length = fallCells (Fintype.card V) e n j := by
  simp only [fallList,List.length_append,List.length_map,length_wordList,tableItems,
    List.length_product,lanes_length,ov.count]
  unfold fallCells wordCells
  ring

/-- Besides the prices, the fallback mentions polynomially many cells, linear in the depth. -/
theorem fall_room (j : ℕ) (a : V) :
    ((fallCmd ov c n j a : Cmd (FallCell V b e)).cells.filter
      fun z => ∀ u v i, z ≠ .price u v i).card ≤ fallCells (Fintype.card V) e n j := by
  have uses := uses_fall (b := b) ov c n j a
  calc _ ≤ (fallList (b := b) ov n j (scalarGates e)).toFinset.card :=
        card_le_card fun z hz => List.mem_toFinset.mpr
          (mem_fallList ov n (uses.cells z (mem_filter.mp hz).1) (mem_filter.mp hz).2)
    _ ≤ (fallList (b := b) ov n j (scalarGates e)).length := List.toFinset_card_le _
    _ = _ := length_fallList ov n j

end Resources

end

end ATSPCore.Cells
