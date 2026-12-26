import MathProofs.ATSPCore.CellShareSearch

/-! The front end with shared engines. The front end of `CellFront` runs, by
chains of tests on the decoded rows, the search for each capped depth `t` and
budget `d`; its code holds the engine of depth `t` once per depth of each of
these searches. Here each search is the shared search of `CellShareSearch` on
the search cells, calling the body of its capped depth, and the bodies are the
`n+1` engines, each stored once. Inlined, the shared front end is exactly
`frontCmd` (`share_front`), so `cell_front` applies unchanged. Stored, its main
command has at most `shareFrontCode` nodes, with no engine gate (the detector
and the interface circuit, each run once, keep their gates), and each body at
most `2g+2n+3`; both are laid out (`sLaidOut_front`) and so assembled within
the sixth power of their dimensions, and the written images determine the front
end. -/
noncomputable section
namespace ATSPCore.Cells
open Finset Circuit
open scoped Classical

variable (V I : Type) [Fintype V] [Fintype I] (b : ℕ)

local notation "n₀" => Fintype.card V

section Program
variable [Emit.Enum V] [Emit.Enum I] [DecidableEq V] [DecidableEq I]

/-- The capped depth of a body: at most the label count. -/
def capIdx (t : ℕ) : Fin (n₀ + 1) := ⟨min t n₀, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩

/-- The engine of capped depth `t` as a body on the cells of the front end. -/
def frontBody (o : Emit.Order V) (t : Fin (n₀ + 1)) : Cmd ((V ⊕ V) ⊕ Cell V I b) :=
  (searchBody o (oracleNet V I b t.val)).rename (Sum.map id Sum.inl)

/-- The shared search for capped depth `t` and budget `d`, on the search cells. -/
def searchAtS (o : Emit.Order V) (t d : ℕ) : SCmd (Cell V I b) (Fin (n₀ + 1)) (V ⊕ V) :=
  ((shareSearch (X := Address V I b) o d).rename Sum.inl).reindex fun _ => capIdx V t

/-- Chains of tests on the decoded rows select the shared search. -/
def selectS (o : Emit.Order V) : SCmd (Cell V I b) (Fin (n₀ + 1)) (V ⊕ V) :=
  SCmd.pick (fun i => .inr (.depthRow i))
    (fun t => SCmd.pick (fun i => .inr (.budgetRow i)) (fun d => searchAtS V I b o t d) 0 n₀)
    0 (n₀-1)

/-- The shared front end. -/
def shareFront (o : Emit.Order V) (J K : ℕ) : SCmd (Cell V I b) (Fin (n₀ + 1)) (V ⊕ V) :=
  .seq (.ofCmd (binaryCmd (fun i => .inr (.depthRow i)) (.inr .carry) (n₀-1) (depthWord V I b J)))
  (.seq (.ofCmd (binaryCmd (fun i => .inr (.budgetRow i)) (.inr .carry) n₀ (budgetWord V I b K)))
  (.seq (selectS V I b o)
    (.test (.inl .found) (.ofCmd (.seq (detectCmd V I b) (wireCmd V I b))) .nop)))

omit [DecidableEq I] in
theorem searchAt_share (o : Emit.Order V) {t : ℕ} (ht : t ≤ n₀) (d : ℕ) :
    (searchAtS V I b o t d).inline (frontBody V I b o) = searchAt V I b o t d := by
  have e := SCmd.inline_rename (Sum.inl : Slot (Address V I b) V → Cell V I b)
    (fun _ => searchBody o (oracleNet V I b t)) (shareSearch (X := Address V I b) o d)
  have hc : (capIdx V t).val = t := Nat.min_eq_left ht
  simp only [searchAtS, SCmd.inline_reindex]
  have f : (frontBody V I b o ∘ fun _ : Unit => capIdx V t) =
      fun _ : Unit => (searchBody o (oracleNet V I b t)).rename (Sum.map id Sum.inl) := by
    funext _
    simp only [Function.comp, frontBody, hc]
  rw [f, e, share_search, searchAt]

omit [DecidableEq I] in
theorem select_share (o : Emit.Order V) :
    (selectS V I b o).inline (frontBody V I b o) = selectCmd V I b o := by
  simp only [selectS, selectCmd, SCmd.inline_pick]
  refine pickCmd_congr _ _ _ fun t _ ht => ?_
  exact pickCmd_congr _ _ _ fun d _ _ => searchAt_share V I b o (by omega) d

/-- Inlined, the shared front end is the front end. -/
theorem share_front (o : Emit.Order V) (J K : ℕ) :
    (shareFront V I b o J K).inline (frontBody V I b o) = frontCmd V I b o J K := by
  simp only [shareFront, frontCmd, SCmd.inline, SCmd.inline_ofCmd, select_share]

end Program

/-- The node bound of the stored shared front end. -/
def shareFrontCode (n a b J K : ℕ) :=
  (2*n+1 + J*(4*n+2)) + (2*n+1 + K*(4*n+2)) + (n+1)*((n+1)*(shareCode n n + 1) + 1) +
    (2*Meter.lowFee n a b + 2*(n*n) + 3) + (2*Emit.prep n a b + 3) + 6

section Resources
variable {V I b} [Emit.Enum V] [Emit.Enum I] [DecidableEq V] [DecidableEq I]

omit [DecidableEq I] in
lemma searchAtS_size (o : Emit.Order V) {d : ℕ} (hd : d ≤ n₀) (t : ℕ) :
    ((searchAtS V I b o t d).enc (Emit.Order.sum o o).items).size ≤ shareCode n₀ n₀ := by
  have h := shareSearch_size (X := Address V I b) o (oracleNet V I b 0) d
  have m : shareCode n₀ d ≤ shareCode n₀ n₀ := by
    unfold shareCode
    have := Nat.mul_le_mul_right (26 * n₀ + 42) (show d + 1 ≤ n₀ + 1 by omega)
    omega
  rw [searchAtS, SCmd.enc_reindex, size_rename, SCmd.enc_rename, size_rename]
  exact h.trans m

/-- The stored main command of the shared front end keeps no engine gate. -/
theorem shareFront_size (o : Emit.Order V) (J K : ℕ) :
    ((shareFront V I b o J K).enc (Emit.Order.sum o o).items).size ≤
      shareFrontCode n₀ (Fintype.card I) b J K := by
  have h₁ := size_binary (fun i => (.inr (.depthRow i) : Cell V I b)) (.inr .carry) (n₀-1)
    (depthWord V I b J)
  have h₂ := size_binary (fun i => (.inr (.budgetRow i) : Cell V I b)) (.inr .carry) n₀
    (budgetWord V I b K)
  have len₁ : (depthWord V I b J).length = J := by simp [depthWord]
  have len₂ : (budgetWord V I b K).length = K := by simp [budgetWord]
  rw [len₁] at h₁
  rw [len₂] at h₂
  have m₁ : J*(4*(n₀-1)+2) ≤ J*(4*n₀+2) := Nat.mul_le_mul_left J (by omega)
  have inner (t : ℕ) :
      (pickCmd (fun j => Sum.inl (Sum.inr (Aux.budgetRow j) : Cell V I b))
        (fun d => (searchAtS V I b o t d).enc (Emit.Order.sum o o).items) 0 n₀).size ≤
        (n₀+1)*(shareCode n₀ n₀ + 1) :=
    size_pick _ _ n₀ 0 fun d _ hd => searchAtS_size o (by omega) t
  have outer := size_pick (fun j => Sum.inl (Sum.inr (Aux.depthRow j) : Cell V I b))
    (fun t => pickCmd (fun j => Sum.inl (Sum.inr (Aux.budgetRow j) : Cell V I b))
      (fun d => (searchAtS V I b o t d).enc (Emit.Order.sum o o).items) 0 n₀)
    (n₀-1) 0 fun t _ _ => inner t
  have m₂ := Nat.mul_le_mul_right ((n₀+1)*(shareCode n₀ n₀ + 1) + 1)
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
  simp only [shareFront, selectS, SCmd.enc, SCmd.enc_ofCmd, SCmd.enc_pick, size_rename, Cmd.size,
    detectCmd, wireCmd] at *
  unfold shareFrontCode
  omega

omit [DecidableEq I] in
lemma searchAtS_binds (o : Emit.Order V) {R : ℕ} (J K : ℕ)
    (hR : obstructionGates n₀ (Fintype.card I) b n₀ ≤ R) (t d : ℕ) (hd : d ≤ n₀) :
    (searchAtS V I b o t d).Binds (FrontAllowed V I b R J K) := by
  refine SCmd.binds_reindex _ (SCmd.binds_rename ?_)
  exact (SCmd.binds_of_uses (shareSearch_uses (c := oracleNet V I b n₀) o d)).mono
    fun z hz => allowed_mono hz ((oracle_size b n₀).trans hR) hd

/-- The shared front end binds its calls to the frames of the search. -/
lemma shareFront_binds (o : Emit.Order V) {R : ℕ} (J K : ℕ)
    (hR : obstructionGates n₀ (Fintype.card I) b n₀ ≤ R) :
    (shareFront V I b o J K).Binds (FrontAllowed V I b R J K) :=
  ⟨SCmd.binds_ofCmd _, SCmd.binds_ofCmd _,
    SCmd.binds_pick _ _ _ 0 fun t _ _ => SCmd.binds_pick _ _ _ 0 fun d _ hd =>
      searchAtS_binds o J K hR t d (by omega), SCmd.binds_ofCmd _, trivial⟩

end Resources
end ATSPCore.Cells

/-! ### Layout of the shared front end -/

namespace ATSPCore.Build
open Finset Circuit ATSPCore.Cells
open scoped Classical

/-- The room bound of the stored main command of the shared front end: the
room of the front end, one flag per body and one per parameter. -/
def shareFrontRoomBound (n a b J K : ℕ) : ℕ := (inputBits n a b + J + K) + (frontCells n a b + (3 * n + 1))

variable (V I : Type) [Fintype V] [Fintype I] [Emit.Enum V] [Emit.Enum I] [DecidableEq V] [DecidableEq I]
  (b : ℕ)

lemma shareFront_outside (o : Emit.Order V) (J K : ℕ) :
    (((shareFront V I b o J K).enc (Emit.Order.sum o o).items).cells \
        (frontInputs V I b J K).image Sum.inl).card ≤
      frontCells (Fintype.card V) (Fintype.card I) b + (3 * Fintype.card V + 1) := by
  let R := obstructionGates (Fintype.card V) (Fintype.card I) b (Fintype.card V) +
    Meter.lowFee (Fintype.card V) (Fintype.card I) b + Emit.prep (Fintype.card V) (Fintype.card I) b
  have u0 : (shareFront V I b o J K).Uses (FrontAllowed V I b R J K) :=
    SCmd.uses_of_inline (body := frontBody V I b o)
      (by rw [share_front]; exact front_uses V I b o J K R le_rfl)
      (shareFront_binds o J K (by omega))
  have u := SCmd.uses_enc (Emit.Order.sum o o).items u0
  have sub : ((shareFront V I b o J K).enc (Emit.Order.sum o o).items).cells \
      (frontInputs V I b J K).image Sum.inl ⊆ (frontRoom V I b R).image Sum.inl ∪ univ.image Sum.inr := by
    intro z hz
    obtain ⟨h1, h2⟩ := mem_sdiff.mp hz
    have q := u.cells z h1
    rcases z with x | p
    · refine mem_union_left _ (mem_image_of_mem _ (mem_frontRoom q fun hi => h2 ?_))
      exact mem_image_of_mem _ (mem_frontInputs V I b q hi)
    · exact mem_union_right _ (mem_image_of_mem _ (mem_univ _))
  refine (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add ?_ ?_))
  · exact card_image_le.trans card_frontRoom
  · refine card_image_le.trans (le_of_eq ?_)
    simp [Fintype.card_sum]
    omega

lemma frontBody_outside (o : Emit.Order V) (t : Fin (Fintype.card V + 1)) :
    ((frontBody V I b o t).cells \
        ((searchInputs (Address V I b) V).image Sum.inr).image (Sum.map id Sum.inl)).card ≤
      2 * Fintype.card V + (obstructionGates (Fintype.card V) (Fintype.card I) b (Fintype.card V) +
        Fintype.card V + 2 + (5 * Fintype.card V + 4)) := by
  have hg := (oracle_size (V := V) (I := I) b t.val).trans
    (Meter.monotone_gates (Nat.le_of_lt_succ t.isLt) _ _)
  have h := body_outside (X := Address V I b) o hg
  calc _ ≤ (((searchBody o (oracleNet V I b t.val)).cells \
          (searchInputs (Address V I b) V).image Sum.inr).image
            (Sum.map id Sum.inl : (V ⊕ V) ⊕ Slot (Address V I b) V → (V ⊕ V) ⊕ Cell V I b)).card := by
        refine card_le_card fun z hz => ?_
        obtain ⟨h1, h2⟩ := mem_sdiff.mp hz
        rw [frontBody, cells_rename] at h1
        obtain ⟨w, hw, rfl⟩ := mem_image.mp h1
        exact mem_image_of_mem _ (mem_sdiff.mpr ⟨hw, fun hw' => h2 (mem_image_of_mem _ hw')⟩)
    _ ≤ _ := card_image_le.trans h

/-- The shared front end is laid out: its main command, with no engine gate,
within `shareFrontRoomBound`, `shareFrontCode` and the label count; each of its
`n+1` bodies, the engine of one capped depth once, within `bodyRoomBound`,
`2g+2n+3` for the largest engine and the label count. -/
theorem sLaidOut_front (o : Emit.Order V) (J K : ℕ) :
    SLaidOut (Emit.Order.sum o o).items (shareFront V I b o J K) (frontBody V I b o)
      (shareFrontRoomBound (Fintype.card V) (Fintype.card I) b J K)
      (shareFrontCode (Fintype.card V) (Fintype.card I) b J K) (Fintype.card V)
      (bodyRoomBound (Fintype.card (Address V I b)) (Fintype.card V)
        (obstructionGates (Fintype.card V) (Fintype.card I) b (Fintype.card V)))
      (2 * obstructionGates (Fintype.card V) (Fintype.card I) b (Fintype.card V) +
        2 * Fintype.card V + 3) (Fintype.card V) := by
  refine ⟨laidOut_room _ _ _ _ _ _ (card_image_le.trans (card_frontInputs V I b J K))
      (shareFront_outside V I b o J K) (shareFront_size o J K) ?_,
    fun t => laidOut_room _ _ _ _ _ _ (card_image_le.trans (card_image_le.trans
      (card_searchInputs (Address V I b) V))) (frontBody_outside V I b o t) ?_ ?_⟩
  · have e := SCmd.top_enc (Emit.Order.sum o o).items (frontBody V I b o) (shareFront V I b o J K)
    rw [share_front] at e
    have t2 := front_top V I b o J K
    have t3 := top_le_pow (Fintype.card V)
    omega
  · have hg := (oracle_size (V := V) (I := I) b t.val).trans
      (Meter.monotone_gates (Nat.le_of_lt_succ t.isLt) _ _)
    rw [frontBody, size_rename, searchBody_size]
    omega
  · have e : (frontBody V I b o t).top = 0 := by
      rw [frontBody, Cmd.top_rename]
      exact Cmd.top_net _ _ _ _ _ _ _ _
    rw [e]
    exact Nat.zero_le _

end ATSPCore.Build
