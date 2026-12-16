import MathProofs.ATSPCore.CellSearch
import MathProofs.ATSPCore.CellRename
import MathProofs.ATSPCore.CellDecode
import MathProofs.ATSPCore.OverlayBits
import MathProofs.ATSPCore.Family

/-! The recovery front end on one store of cells. Two little-endian words give the
walk depth and the deletion budget. They are decoded into saturated prefix rows,
and chains of tests on the rows run the depth-first search for the capped depth
and budget. On success the mandatory-arc detector and the interface circuit read
the found mask where the search left it and write the prepared ports. These ports
are exactly the input of the optimization schedule. The search engine, the
detector and the interface circuit are the generated programs for the orders of
`Enum`. The command depends on the dimensions and on the two word lengths. -/
noncomputable section
namespace ATSPCore.Cells
open Finset Circuit
open scoped Classical

/-- Cells besides those of the search: the two words, their decoded rows, a carry
cell, the mandatory arcs and the prepared ports. -/
inductive Aux (V O : Type)
  | depth (j : ℕ)
  | budget (j : ℕ)
  | depthRow (i : ℕ)
  | budgetRow (i : ℕ)
  | carry
  | arc (e : V × V)
  | port (o : O)

variable (V I : Type) [Fintype V] [Fintype I] (b : ℕ)

local notation "n₀" => Fintype.card V

/-- The store of the front end: the cells of the search and the auxiliary cells. -/
abbrev Cell := Slot (Address V I b) V ⊕ Aux V (Emit.Outlet V I b)

def depthWord (J : ℕ) : List (Cell V I b) := List.ofFn fun j : Fin J => .inr (.depth j)
def budgetWord (K : ℕ) : List (Cell V I b) := List.ofFn fun j : Fin K => .inr (.budget j)

/-- The inputs of the detector: the data and the found mask. -/
def detectIn : Address V I b ⊕ V → Cell V I b :=
  Sum.elim (fun x => .inl (.input x)) fun v => .inl (.result v)

/-- The inlets of the interface circuit: the data, the found mask, the mandatory arcs,
and the original prices as exceptional prices. -/
def inletIn : Emit.Inlet V I b → Cell V I b :=
  Sum.elim (fun x => .inl (.input x)) (Sum.elim (fun v => .inl (.result v))
    (Sum.elim (fun e => .inr (.arc e)) fun p => .inl (.input (.inl p))))

set_option synthInstance.maxSize 256

section Program
variable [Emit.Enum V] [Emit.Enum I] [DecidableEq V] [DecidableEq I]

/-- The search for capped depth `t` and budget `d`, on the search cells. -/
def searchAt (o : Emit.Order V) (t d : ℕ) : Cmd (Cell V I b) :=
  (searchCmd o (oracleNet V I b t) d).rename Sum.inl

/-- Chains of tests on the decoded rows select the search. -/
def selectCmd (o : Emit.Order V) : Cmd (Cell V I b) :=
  pickCmd (fun i => .inr (.depthRow i))
    (fun t => pickCmd (fun i => .inr (.budgetRow i)) (fun d => searchAt V I b o t d) 0 n₀)
    0 (n₀-1)

/-- The mandatory-arc detector on the data and the found mask. -/
def detectCmd : Cmd (Cell V I b) :=
  netCmd (.inl .zero) (detectIn V I b) (fun t => .inl (.tape t)) (Meter.detectNet V I b)
    (Emit.Enum.items (V × V)) fun e => .inr (.arc e)

/-- The interface circuit, writing the prepared ports. -/
def wireCmd : Cmd (Cell V I b) :=
  netCmd (.inl .zero) (inletIn V I b) (fun t => .inl (.tape t)) (Emit.wiring V I b)
    (Emit.Enum.items (Emit.Outlet V I b)) fun o => .inr (.port o)

/-- Decode both words, run the selected search and, on success, prepare the ports. -/
def frontCmd (o : Emit.Order V) (J K : ℕ) : Cmd (Cell V I b) :=
  .seq (binaryCmd (fun i => .inr (.depthRow i)) (.inr .carry) (n₀-1) (depthWord V I b J))
  (.seq (binaryCmd (fun i => .inr (.budgetRow i)) (.inr .carry) n₀ (budgetWord V I b K))
  (.seq (selectCmd V I b o)
    (.test (.inl .found) (.seq (detectCmd V I b) (wireCmd V I b)) .nop)))

end Program

/-- The decoded answer of a final store. -/
def frontAnswer (s : Store (Cell V I b)) : Option (Mask V) := answer fun z => s (.inl z)

/-- The prepared ports of a final store. -/
def ports (s : Store (Cell V I b)) : Emit.Outlet V I b → Bool := fun o => s (.inr (.port o))

/-- The data cells hold the fields of `a` and the zero cell is clear. -/
structure Loaded (a : Instance V I b) (s : Store (Cell V I b)) : Prop where
  zero : s (.inl .zero) = false
  input : ∀ x, s (.inl (.input x)) = fields a x

/-- The steps besides the search: both decodings, the two chains of tests, the
search's initialization, the success test, the detector and the interface circuit. -/
def frontFee (n a b J K : ℕ) :=
  (n + J*(2*n)) + (n + K*(2*n)) + (2*n+2) + (n+1) + 1 + (Meter.lowFee n a b + n*n) +
    Emit.prep n a b

section Simulation
variable [Emit.Enum V] [Emit.Enum I] [DecidableEq V] [DecidableEq I]
variable {V I b}

omit [Fintype V] [Fintype I] [Emit.Enum V] [Emit.Enum I] [DecidableEq V] [DecidableEq I] in
lemma inl_injective : Function.Injective (Sum.inl : Slot (Address V I b) V → Cell V I b) :=
  Sum.inl_injective

omit [Fintype V] [Fintype I] [Emit.Enum V] [Emit.Enum I] [DecidableEq V] [DecidableEq I] in
lemma depth_lane (J : ℕ) :
    ∀ w ∈ depthWord V I b J, Lane (fun i => (.inr (.depthRow i) : Cell V I b)) (.inr .carry) w := by
  intro w hw
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hw
  exact ⟨fun i k e => by simpa using e,by simp,by simp,by simp⟩

omit [Fintype V] [Fintype I] [Emit.Enum V] [Emit.Enum I] [DecidableEq V] [DecidableEq I] in
lemma budget_lane (K : ℕ) :
    ∀ w ∈ budgetWord V I b K, Lane (fun i => (.inr (.budgetRow i) : Cell V I b)) (.inr .carry) w := by
  intro w hw
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hw
  exact ⟨fun i k e => by simpa using e,by simp,by simp,by simp⟩

omit [Fintype I] [Emit.Enum V] [Emit.Enum I] [DecidableEq V] [DecidableEq I] in
/-- The search writes only scratch cells, never the zero cell or the data. -/
lemma search_into (o : Emit.Order V) (c : Net (Address V I b ⊕ V) V) (d : ℕ) :
    (searchCmd o c d).Into (Scratch (d+1)) := by
  have h := (level_into o c d).mono fun _ => scratch_succ
  simp [searchCmd,Cmd.Into,Scratch,h]

omit [DecidableEq I] in
/-- The selected search runs on the search cells and leaves the rest of the store. -/
lemma select_run (o : Emit.Order V) (a : Instance V I b) (s : Store (Cell V I b))
    (h : Loaded V I b a s) (v e : ℕ)
    (hv : ∀ j < n₀-1, s (.inr (.depthRow j)) = decide (j < v))
    (he : ∀ j < n₀, s (.inr (.budgetRow j)) = decide (j < e)) :
    let t := cap V v
    let d := min e n₀
    let g := obstructionGates n₀ (Fintype.card I) b t
    ∃ s' u, Runs (selectCmd V I b o) s s' u ∧
      frontAnswer V I b s' = (searchBits o (oracleNet V I b t) (fields a) e).value ∧
      SearchAnswer a v e (frontAnswer V I b s') ∧ Loaded V I b a s' ∧
      (∀ z, (∀ x, Sum.inl x ≠ z) → s' z = s z) ∧
      u ≤ (7*n₀+7) * time n₀ g t d + n₀ + 1 + (2*n₀+2) := by
  dsimp only
  obtain ⟨-,ok⟩ := cell_recognition (V := V) (I := I) b v
  obtain ⟨-,-,run⟩ := ok o e
  obtain ⟨s₁,u₁,r₁,e₁,a₁,b₁⟩ := run a (fun z => s (.inl z)) h.zero h.input
  obtain ⟨s₂,r₂,v₂,k₂⟩ := r₁.rename inl_injective s fun _ => rfl
  have ans : frontAnswer V I b s₂ = answer s₁ := by
    unfold frontAnswer
    congr 1
    exact funext v₂
  have kept (z : Slot (Address V I b) V) (hz : ¬ Scratch (min e n₀ + 1) z) :
      s₂ (.inl z) = s (.inl z) := by
    rw [v₂]
    exact r₁.frame fun hw => hz ((search_into o _ _).writes z hw)
  have loaded : Loaded V I b a s₂ :=
    ⟨(kept .zero (by simp [Scratch])).trans h.zero,
      fun x => (kept (.input x) (by simp [Scratch])).trans (h.input x)⟩
  -- the inner chain selects the budget
  obtain ⟨u₂,le₂,r₃⟩ := pick_run (fun i => (.inr (.budgetRow i) : Cell V I b))
    (fun d => searchAt V I b o (cap V v) d) e n₀ 0 s s₂ u₁ (Nat.zero_le _)
    (fun j _ hj => he j (by omega)) (by
      rw [Nat.zero_add]
      exact r₂)
  -- the outer chain selects the depth
  obtain ⟨u₃,le₃,r₄⟩ := pick_run (fun i => (.inr (.depthRow i) : Cell V I b))
    (fun t => pickCmd (fun i => .inr (.budgetRow i)) (fun d => searchAt V I b o t d) 0 n₀)
    v (n₀-1) 0 s s₂ (u₁+u₂) (Nat.zero_le _) (fun j _ hj => hv j (by omega)) (by
      rw [Nat.zero_add]
      exact r₃)
  refine ⟨s₂,_,r₄,by rw [ans,e₁],by rw [ans]; exact a₁,loaded,fun z hz => k₂ z hz,?_⟩
  have : n₀ - 1 + 1 ≤ n₀ + 1 := by omega
  omega

/-- The detector and the interface circuit leave the prepared ports of the found core.
They write only registers, arc cells and ports. -/
lemma handoff_run (a : Instance V I b) (s : Store (Cell V I b)) (h : Loaded V I b a s) :
    let m := fun v => s (.inl (.result v))
    ∃ s' u, Runs (.seq (detectCmd V I b) (wireCmd V I b)) s s' u ∧
      (∀ z, (∀ t, z ≠ .inl (.tape t)) → (∀ e, z ≠ .inr (.arc e)) →
        (∀ o, z ≠ .inr (.port o)) → s' z = s z) ∧
      Emit.unpackData (ports V I b s') =
        (Meter.fitted a (subsetOf m) (a.N.low a.w) a.w a.price).packet ∧
      Emit.unpackPrices (ports V I b s') = Meter.prices b a.w ∧
      u ≤ Meter.lowFee n₀ (Fintype.card I) b + n₀*n₀ + Emit.prep n₀ (Fintype.card I) b := by
  intro m
  -- the detector
  have wd : Wiring (.inl .zero : Cell V I b) (detectIn V I b) (fun t => .inl (.tape t)) :=
    ⟨by simp,fun t i => by cases i <;> simp [detectIn],fun t u e => by simpa using e⟩
  obtain ⟨s₁,r₁,out₁,keep₁⟩ := net_run wd (Meter.detectNet V I b) (Emit.Enum.items (V × V))
    (fun e => .inr (.arc e)) Emit.Enum.nodup (fun _ _ e => by simpa using e) (by simp) (by simp)
    (fun _ i => by cases i <;> simp [detectIn]) s h.zero
  have far₁ (z : Cell V I b) (ht : ∀ t, z ≠ .inl (.tape t)) (ha : ∀ e, z ≠ .inr (.arc e)) :
      s₁ z = s z := keep₁ z (fun t _ => (ht t).symm) fun e _ => (ha e).symm
  have hx : (fun i => s (detectIn V I b i)) = load (a,subsetOf m) := by
    funext i
    cases i with
    | inl x => simp [detectIn,load,h.input]
    | inr v => simp [detectIn,load,Meter.revector,m]
  obtain ⟨-,det⟩ := Meter.generated_detector (V := V) (I := I) (b := b)
  have arcs (e : V × V) : s₁ (.inr (.arc e)) = Meter.asEdge (a.N.low a.w) e := by
    rw [out₁ e (Emit.Enum.full e),hx]
    have := (det a (subsetOf m)).1 e.1 e.2
    rw [fire_exact] at this
    exact Bool.eq_iff_iff.mpr (this.trans (by simp [Meter.asEdge]))
  -- the interface circuit
  have ww : Wiring (.inl .zero : Cell V I b) (inletIn V I b) (fun t => .inl (.tape t)) :=
    ⟨by simp,fun t i => by rcases i with x|v|e|p <;> simp [inletIn],
      fun t u e => by simpa using e⟩
  have z₁ : s₁ (.inl .zero) = false := (far₁ (.inl .zero) (by simp) (by simp)).trans h.zero
  obtain ⟨s₂,r₂,out₂,keep₂⟩ := net_run ww (Emit.wiring V I b)
    (Emit.Enum.items (Emit.Outlet V I b)) (fun o => .inr (.port o)) Emit.Enum.nodup
    (fun _ _ e => by simpa using e) (by simp) (by simp)
    (fun _ i => by rcases i with x|v|e|p <;> simp [inletIn]) s₁ z₁
  have far₂ (z : Cell V I b) (ht : ∀ t, z ≠ .inl (.tape t)) (hp : ∀ o, z ≠ .inr (.port o)) :
      s₂ z = s₁ z := keep₂ z (fun t _ => (ht t).symm) fun o _ => (hp o).symm
  have data₁ (x : Address V I b) : s₁ (.inl (.input x)) = fields a x :=
    (far₁ (.inl (.input x)) (by simp) (by simp)).trans (h.input x)
  have mask₁ (v : V) : s₁ (.inl (.result v)) = m v := far₁ (.inl (.result v)) (by simp) (by simp)
  have src : (fun i => s₁ (inletIn V I b i)) =
      Meter.source a (subsetOf m) (a.N.low a.w) a.w := by
    funext i
    rcases i with x|v|e|⟨u,w,j⟩
    · exact data₁ x
    · show s₁ (.inl (.result v)) = vector (subsetOf m) v
      rw [mask₁,Meter.revector]
    · exact arcs e
    exact data₁ _
  have hy (o : Emit.Outlet V I b) :
      ports V I b s₂ o = true ↔ Emit.Rewired (Meter.source a (subsetOf m) (a.N.low a.w) a.w) o := by
    rw [ports,out₂ o (Emit.Enum.full o),src]
    exact Emit.wired _ o
  have count₁ : (Emit.Enum.items (V × V)).length = n₀*n₀ := by
    rw [Emit.Enum.count,Fintype.card_prod]
  have count₂ : (Emit.Enum.items (Emit.Outlet V I b)).length = Fintype.card (Emit.Outlet V I b) :=
    Emit.Enum.count
  have l₁ := (Meter.generated_detector (V := V) (I := I) (b := b)).1
  have l₂ := Emit.wiring_length V I b
  refine ⟨s₂,_,r₁.seq r₂,fun z ht ha hp => (far₂ z ht hp).trans (far₁ z ht ha),
    Meter.prepared_data a _ _ _ hy a.price,Meter.prepared_prices a _ _ _ hy,?_⟩
  rw [count₁,count₂]
  omega

/-- The whole front end: the answer of the search for the decoded parameters and, on
success, the prepared ports of the found core, after the search time plus `frontFee`.
The data and the decoded depth row are unchanged at the end, so a continuation can
select its kit by the same chain of tests. -/
theorem front_run (o : Emit.Order V) (J K : ℕ) (a : Instance V I b) (s : Store (Cell V I b))
    (h : Loaded V I b a s) :
    let depth := (depthWord V I b J).map s
    let budget := (budgetWord V I b K).map s
    let t := cap V (Meter.number depth)
    let d := min (Meter.number budget) n₀
    let g := obstructionGates n₀ (Fintype.card I) b t
    ∃ s' u, Runs (frontCmd V I b o J K) s s' u ∧
      frontAnswer V I b s' =
        (searchBits o (oracleNet V I b t) (fields a) (Meter.number budget)).value ∧
      SearchAnswer a (Meter.number depth) (Meter.number budget) (frontAnswer V I b s') ∧
      Loaded V I b a s' ∧
      (∀ j < n₀-1, s' (.inr (.depthRow j)) = decide (j < Meter.number depth)) ∧
      (∀ m, frontAnswer V I b s' = some m →
        Emit.unpackData (ports V I b s') =
          (Meter.fitted a (subsetOf m) (a.N.low a.w) a.w a.price).packet ∧
        Emit.unpackPrices (ports V I b s') = Meter.prices b a.w) ∧
      u ≤ frontFee n₀ (Fintype.card I) b J K + (7*n₀+7) * time n₀ g t d := by
  intro depth budget
  dsimp only
  -- decode the depth word
  obtain ⟨s₁,u₁,r₁,b₁,v₁,k₁⟩ := binary_run (n₀-1) (fun i j e => by simpa using e)
    (depthWord V I b J) (depth_lane J) s
  have keep₁ (z : Cell V I b) (hz : ∀ i, z ≠ .inr (.depthRow i)) (hc : z ≠ .inr .carry) :
      s₁ z = s z := k₁ z (fun i _ => hz i) hc
  -- decode the budget word
  obtain ⟨s₂,u₂,r₂,b₂,v₂,k₂⟩ := binary_run n₀ (fun i j e => by simpa using e)
    (budgetWord V I b K) (budget_lane K) s₁
  have keep₂ (z : Cell V I b) (hz : ∀ i, z ≠ .inr (.budgetRow i)) (hc : z ≠ .inr .carry) :
      s₂ z = s₁ z := k₂ z (fun i _ => hz i) hc
  have wb : (budgetWord V I b K).map s₁ = budget := by
    refine List.map_congr_left fun w hw => ?_
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hw
    exact keep₁ _ (by simp) (by simp)
  have l₂ : Loaded V I b a s₂ :=
    ⟨by rw [keep₂ _ (by simp) (by simp),keep₁ _ (by simp) (by simp),h.zero],
      fun x => by rw [keep₂ _ (by simp) (by simp),keep₁ _ (by simp) (by simp),h.input]⟩
  have rows₁ (j : ℕ) (hj : j < n₀-1) :
      s₂ (.inr (.depthRow j)) = decide (j < Meter.number depth) := by
    rw [keep₂ _ (by simp) (by simp)]
    exact v₁ j hj
  have rows₂ (j : ℕ) (hj : j < n₀) :
      s₂ (.inr (.budgetRow j)) = decide (j < Meter.number budget) := by
    rw [v₂ j hj,wb]
  -- run the selected search
  obtain ⟨s₃,u₃,r₃,e₃,a₃,l₃,k₃,b₃⟩ := select_run o a s₂ l₂ _ _ rows₁ rows₂
  have rows₃ (j : ℕ) (hj : j < n₀-1) :
      s₃ (.inr (.depthRow j)) = decide (j < Meter.number depth) :=
    (k₃ _ fun _ => by simp).trans (rows₁ j hj)
  have len₁ : (depthWord V I b J).length = J := by simp [depthWord]
  have len₂ : (budgetWord V I b K).length = K := by simp [budgetWord]
  rw [len₁] at b₁
  rw [len₂] at b₂
  have m₁ : J*(2*(n₀-1)) ≤ J*(2*n₀) := Nat.mul_le_mul_left J (by omega)
  unfold frontFee
  -- on success, hand the mask to the detector and the interface circuit
  by_cases hf : s₃ (.inl .found) = true
  · obtain ⟨s₄,u₄,r₄,far,d₄,p₄,b₄⟩ := handoff_run a s₃ l₃
    have same : frontAnswer V I b s₄ = frontAnswer V I b s₃ := by
      have f₄ := far (.inl .found) (by simp) (by simp) (by simp)
      have res₄ (v : V) := far (.inl (.result v)) (by simp) (by simp) (by simp)
      simp only [frontAnswer,answer,f₄,res₄]
    have l₄ : Loaded V I b a s₄ :=
      ⟨(far (.inl .zero) (by simp) (by simp) (by simp)).trans l₃.zero,
        fun x => (far (.inl (.input x)) (by simp) (by simp) (by simp)).trans (l₃.input x)⟩
    have some₃ : frontAnswer V I b s₃ = some fun v => s₃ (.inl (.result v)) := by
      simp [frontAnswer,answer,hf]
    refine ⟨s₄,_,r₁.seq (r₂.seq (r₃.seq (Runs.yes hf r₄))),by rw [same,e₃],
      by rw [same]; exact a₃,l₄,
      fun j hj => (far _ (by simp) (by simp) (by simp)).trans (rows₃ j hj),fun m hm => ?_,
      by omega⟩
    rw [same,some₃] at hm
    have := Option.some.inj hm
    subst this
    exact ⟨d₄,p₄⟩
  have hf' : s₃ (.inl .found) = false := by simpa using hf
  have none₃ : frontAnswer V I b s₃ = none := by simp [frontAnswer,answer,hf']
  refine ⟨s₃,_,r₁.seq (r₂.seq (r₃.seq (Runs.no hf' (.nop s₃)))),e₃,a₃,l₃,rows₃,
    fun m hm => ?_,by omega⟩
  rw [none₃] at hm
  cases hm

end Simulation

section Resources

/-- A bound on the code of the search for every capped depth and budget. -/
def searchCode (n a b : ℕ) := (n+1)*(2*obstructionGates n a b n + 24*n + 43) + 2*n + 4

/-- A bound on the code of the front end. -/
def frontCode (n a b J K : ℕ) :=
  (2*n+1 + J*(4*n+2)) + (2*n+1 + K*(4*n+2)) + (n+1)*((n+1)*(searchCode n a b + 1) + 1) +
    (2*Meter.lowFee n a b + 2*(n*n) + 3) + (2*Emit.prep n a b + 3) + 6

/-- A bound on the cells besides the inputs. -/
def frontCells (n a b : ℕ) :=
  (obstructionGates n a b n + Meter.lowFee n a b + Emit.prep n a b) + n + 2 + (n+1)*(5*n+4) +
    (2*n + 1 + n*n + Emit.outletCount n a b)

/-- The inputs of the front end: the data and the two words. -/
def Input : Cell V I b → Prop
  | .inl (.input _) => True
  | .inr (.depth _) => True
  | .inr (.budget _) => True
  | _ => False

/-- The cells a command mentions besides the inputs. -/
def frontWork (p : Cmd (Cell V I b)) : Finset (Cell V I b) :=
  p.cells.filter fun z => ¬ Input V I b z

/-- Cells that the front end may mention, with `R` registers. -/
def FrontAllowed (R J K : ℕ) : Cell V I b → Prop
  | .inl z => Allowed R n₀ z
  | .inr (.depth j) => j < J
  | .inr (.budget j) => j < K
  | .inr (.depthRow i) => i < n₀
  | .inr (.budgetRow i) => i < n₀
  | .inr .carry => True
  | .inr (.arc _) => True
  | .inr (.port _) => True

/-- The two rows, the carry, the arcs and the ports. -/
def auxPlace : (Fin n₀ ⊕ Fin n₀) ⊕ (Unit ⊕ (V × V) ⊕ Emit.Outlet V I b) → Cell V I b
  | .inl (.inl i) => .inr (.depthRow i)
  | .inl (.inr i) => .inr (.budgetRow i)
  | .inr (.inl _) => .inr .carry
  | .inr (.inr (.inl e)) => .inr (.arc e)
  | .inr (.inr (.inr o)) => .inr (.port o)

def frontRoom (R : ℕ) : Finset (Cell V I b) :=
  (room R n₀ : Finset (Slot (Address V I b) V)).image Sum.inl ∪ univ.image (auxPlace V I b)

variable {V I b}

lemma size_net {A X O : Type} (zero : A) (inp : X → A) (reg : ℕ → A) (c : Net X O)
    (outs : List O) (cell : O → A) :
    (netCmd zero inp reg c outs cell).size = 2*c.ops.length + 2*outs.length + 3 := by
  simp only [netCmd,Cmd.size,size_tape,copy,size_each_gate]
  omega

omit [Fintype V] in
lemma allowed_mono {X : Type} {g g' d d' : ℕ} {z : Slot X V} (h : Allowed g d z) (hg : g ≤ g')
    (hd : d ≤ d') : Allowed g' d' z := by
  cases z <;> simp only [Allowed] at h ⊢ <;> omega

lemma card_aux (n : ℕ) (W O : Type) [Fintype W] [Fintype O] :
    Fintype.card ((Fin n ⊕ Fin n) ⊕ (Unit ⊕ W ⊕ O)) =
      2*n + 1 + Fintype.card W + Fintype.card O := by
  simp only [Fintype.card_sum,Fintype.card_fin,Fintype.card_unit]
  ring

lemma mem_frontRoom {R J K : ℕ} {z : Cell V I b} (h : FrontAllowed V I b R J K z)
    (hz : ¬ Input V I b z) : z ∈ frontRoom V I b R := by
  rcases z with z|z
  · refine mem_union_left _ (mem_image_of_mem _ (mem_room h fun i e => hz ?_))
    subst e
    trivial
  refine mem_union_right _ (mem_image.mpr ?_)
  cases z with
  | depth j => exact (hz trivial).elim
  | budget j => exact (hz trivial).elim
  | depthRow i => exact ⟨.inl (.inl ⟨i,h⟩),mem_univ _,rfl⟩
  | budgetRow i => exact ⟨.inl (.inr ⟨i,h⟩),mem_univ _,rfl⟩
  | carry => exact ⟨.inr (.inl ()),mem_univ _,rfl⟩
  | arc e => exact ⟨.inr (.inr (.inl e)),mem_univ _,rfl⟩
  | port o => exact ⟨.inr (.inr (.inr o)),mem_univ _,rfl⟩

lemma card_frontRoom :
    (frontRoom V I b (obstructionGates n₀ (Fintype.card I) b n₀ +
      Meter.lowFee n₀ (Fintype.card I) b + Emit.prep n₀ (Fintype.card I) b)).card ≤
      frontCells n₀ (Fintype.card I) b := by
  refine (card_union_le _ _).trans (Nat.add_le_add (card_image_le.trans (card_room _ n₀))
    (card_image_le.trans (le_of_eq ?_)))
  rw [card_univ,card_aux,Fintype.card_prod,Emit.out_count]

variable [Emit.Enum V] [Emit.Enum I] [DecidableEq V] [DecidableEq I]

omit [DecidableEq I] in
lemma searchAt_size (o : Emit.Order V) {t d : ℕ} (ht : t ≤ n₀) (hd : d ≤ n₀) :
    (searchAt V I b o t d).size ≤ searchCode n₀ (Fintype.card I) b := by
  have c := search_code o (oracleNet V I b t) d
  have g := (oracle_size (V := V) (I := I) b t).trans (Meter.monotone_gates ht _ _)
  have m := Nat.mul_le_mul (show d+1 ≤ n₀+1 by omega)
    (show 2*(oracleNet V I b t).ops.length + 24*n₀ + 43 ≤
      2*obstructionGates n₀ (Fintype.card I) b n₀ + 24*n₀ + 43 by omega)
  rw [searchAt,size_rename]
  unfold searchCode
  omega

omit [DecidableEq I] in
lemma searchAt_uses (o : Emit.Order V) {t d R J K : ℕ}
    (ht : obstructionGates n₀ (Fintype.card I) b t ≤ R) (hd : d ≤ n₀) :
    (searchAt V I b o t d).Uses (FrontAllowed V I b R J K) := by
  apply uses_rename
  have u : (searchCmd o (oracleNet V I b t) d).Uses
      (Allowed (oracleNet V I b t).ops.length d) :=
    ⟨by simp [put,Cmd.Uses,Allowed],by simp [put,Cmd.Uses,Allowed],level_uses o _ d⟩
  exact u.mono fun z hz => allowed_mono hz ((oracle_size b t).trans ht) hd

variable (V I b)

/-- The code is polynomial in the dimensions and linear in the word lengths. -/
theorem front_code (o : Emit.Order V) (J K : ℕ) :
    (frontCmd V I b o J K).size ≤ frontCode n₀ (Fintype.card I) b J K := by
  have h₁ := size_binary (fun i => (.inr (.depthRow i) : Cell V I b)) (.inr .carry) (n₀-1)
    (depthWord V I b J)
  have h₂ := size_binary (fun i => (.inr (.budgetRow i) : Cell V I b)) (.inr .carry) n₀
    (budgetWord V I b K)
  have len₁ : (depthWord V I b J).length = J := by simp [depthWord]
  have len₂ : (budgetWord V I b K).length = K := by simp [budgetWord]
  rw [len₁] at h₁
  rw [len₂] at h₂
  have m₁ : J*(4*(n₀-1)+2) ≤ J*(4*n₀+2) := Nat.mul_le_mul_left J (by omega)
  have inner (t : ℕ) (ht : t ≤ n₀) :
      (pickCmd (fun i => (.inr (.budgetRow i) : Cell V I b)) (fun d => searchAt V I b o t d)
        0 n₀).size ≤ (n₀+1)*(searchCode n₀ (Fintype.card I) b + 1) :=
    size_pick _ _ n₀ 0 fun d _ hd => searchAt_size o ht (by omega)
  have outer := size_pick (fun i => (.inr (.depthRow i) : Cell V I b))
    (fun t => pickCmd (fun i => .inr (.budgetRow i)) (fun d => searchAt V I b o t d) 0 n₀)
    (n₀-1) 0 fun t _ ht => inner t (by omega)
  have m₂ := Nat.mul_le_mul_right ((n₀+1)*(searchCode n₀ (Fintype.card I) b + 1) + 1)
    (show n₀ - 1 + 1 ≤ n₀ + 1 by omega)
  have d₁ := size_net (.inl .zero : Cell V I b) (detectIn V I b) (fun t => .inl (.tape t))
    (Meter.detectNet V I b) (Emit.Enum.items (V × V)) fun e => .inr (.arc e)
  have d₂ := size_net (.inl .zero : Cell V I b) (inletIn V I b) (fun t => .inl (.tape t))
    (Emit.wiring V I b) (Emit.Enum.items (Emit.Outlet V I b)) fun o => .inr (.port o)
  have l₁ := (Meter.generated_detector (V := V) (I := I) (b := b)).1
  have l₂ := Emit.wiring_length V I b
  have c₁ : (Emit.Enum.items (V × V)).length = n₀*n₀ := by rw [Emit.Enum.count,Fintype.card_prod]
  have c₂ : (Emit.Enum.items (Emit.Outlet V I b)).length = Fintype.card (Emit.Outlet V I b) :=
    Emit.Enum.count
  simp only [frontCmd,selectCmd,detectCmd,wireCmd,Cmd.size] at *
  unfold frontCode
  omega

/-- The front end stores the registers of its largest program, the shared cells of the
search, one frame per depth, the two rows, the carry, the arcs and the ports. -/
theorem front_room (o : Emit.Order V) (J K : ℕ) :
    (frontWork V I b (frontCmd V I b o J K)).card ≤ frontCells n₀ (Fintype.card I) b := by
  let R := obstructionGates n₀ (Fintype.card I) b n₀ + Meter.lowFee n₀ (Fintype.card I) b +
    Emit.prep n₀ (Fintype.card I) b
  have l₁ := (Meter.generated_detector (V := V) (I := I) (b := b)).1
  have l₂ := Emit.wiring_length V I b
  have words₁ : ∀ w ∈ depthWord V I b J, FrontAllowed V I b R J K w := by
    intro w hw
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hw
    exact j.isLt
  have words₂ : ∀ w ∈ budgetWord V I b K, FrontAllowed V I b R J K w := by
    intro w hw
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hw
    exact j.isLt
  have sel : (selectCmd V I b o).Uses (FrontAllowed V I b R J K) := by
    apply uses_pick _ 0 (fun j _ hj => (show j < n₀ by omega))
    intro t _ ht
    apply uses_pick _ 0 (fun j _ hj => (show j < n₀ by omega))
    intro d _ hd
    exact searchAt_uses o ((Meter.monotone_gates (by omega) _ _).trans (by omega)) (by omega)
  have det : (detectCmd V I b).Uses (FrontAllowed V I b R J K) :=
    uses_net trivial (fun i => by cases i <;> trivial)
      (fun u hu => show u < R by omega) fun _ => trivial
  have wire : (wireCmd V I b).Uses (FrontAllowed V I b R J K) :=
    uses_net trivial (fun i => by rcases i with x|v|e|p <;> trivial)
      (fun u hu => show u < R by omega) fun _ => trivial
  have uses : (frontCmd V I b o J K).Uses (FrontAllowed V I b R J K) :=
    ⟨uses_binary (fun j hj => (show j < n₀ by omega)) trivial _ words₁,
      uses_binary (fun j hj => hj) trivial _ words₂,sel,trivial,⟨det,wire⟩,trivial⟩
  refine (card_le_card fun z hz => ?_).trans card_frontRoom
  rw [frontWork,mem_filter] at hz
  exact mem_frontRoom (uses.cells z hz.1) hz.2

/-- The recovery front end on cells, for word lengths `J` and `K`: code polynomial in the
dimensions and linear in the word lengths, polynomially many cells besides the inputs, and
the run of `front_run`: the search answer for the decoded depth and budget and, on success,
the prepared ports of the found core, after the search time plus `frontFee`. -/
theorem cell_front (o : Emit.Order V) (J K : ℕ) :
    (frontCmd V I b o J K).size ≤ frontCode n₀ (Fintype.card I) b J K ∧
    (frontWork V I b (frontCmd V I b o J K)).card ≤ frontCells n₀ (Fintype.card I) b ∧
    ∀ (a : Instance V I b) (s : Store (Cell V I b)), Loaded V I b a s →
      let depth := (depthWord V I b J).map s
      let budget := (budgetWord V I b K).map s
      let t := cap V (Meter.number depth)
      let d := min (Meter.number budget) n₀
      let g := obstructionGates n₀ (Fintype.card I) b t
      ∃ s' u, Runs (frontCmd V I b o J K) s s' u ∧
        frontAnswer V I b s' =
          (searchBits o (oracleNet V I b t) (fields a) (Meter.number budget)).value ∧
        SearchAnswer a (Meter.number depth) (Meter.number budget) (frontAnswer V I b s') ∧
        Loaded V I b a s' ∧
        (∀ j < n₀-1, s' (.inr (.depthRow j)) = decide (j < Meter.number depth)) ∧
        (∀ m, frontAnswer V I b s' = some m →
          Emit.unpackData (ports V I b s') =
            (Meter.fitted a (subsetOf m) (a.N.low a.w) a.w a.price).packet ∧
          Emit.unpackPrices (ports V I b s') = Meter.prices b a.w) ∧
        u ≤ frontFee n₀ (Fintype.card I) b J K + (7*n₀+7) * time n₀ g t d :=
  ⟨front_code V I b o J K,front_room V I b o J K,fun a s h => front_run o J K a s h⟩

end Resources

end ATSPCore.Cells
