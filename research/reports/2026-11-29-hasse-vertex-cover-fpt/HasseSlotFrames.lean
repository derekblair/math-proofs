import HasseSignedOffsets

/-! Slot multiplicities occupy work 4. Work 5 holds a stack of parent
vectors, each with the same number of slots even as the alphabet shrinks. -/
namespace HasseCounting.Stack.SampleSweep
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open Reg Arith Routines
local notation:max v "[" k " ↦ " t "]" => Function.update v k t

def slotState (s : Store Reg) (M : ℕ) (xs : List ℕ) (hist : List Bool) (i : ℕ) :=
  s[work 4 ↦ ulist xs][work 5 ↦ hist][work 6 ↦ List.nil][work 7 ↦ unary i]
    [work 8 ↦ List.nil][work 9 ↦ List.nil][work 10 ↦ unary M]

def seedSlots : Flow Reg :=
  times (work 10) (work 8) (.seq (put (work 4) false) (put (work 4) true))

/-- Two pushes per slot, one loop test per pass, the counter return
and both terminating tests. -/
theorem seedSlots_exact (s : Store Reg) (M : ℕ) (hist : List Bool) :
    Runs seedSlots (slotState s M List.nil hist 0)
      (slotState s M (List.ofFn (fun _ : Fin M => 1)) hist 0) (M*3+M+2) := by
  let S := fun j => slotState s M (List.replicate j 1) hist 0
  have b := times_runs (I := work 10) (I' := work 8)
    (p := .seq (put (work 4) false) (put (work 4) true)) (by decide)
    (by simp [Flow.Avoids,put,Code.avoids])
    (by simp [Flow.Avoids,put,Code.avoids]) M S (fun _ => 2) (by
      intro j _
      refine ((put_runs (work 4) false (S j)).seq (put_runs (work 4) true _)).congr ?_ rfl
      funext x
      by_cases h : x = work 4
      · subst x; simp [S,slotState,List.replicate_succ,unary_succ]
      simp [S,slotState,Function.update_apply,h])
  have eq : List.ofFn (fun _ : Fin M => (1 : ℕ)) = List.replicate M 1 := by
    apply List.ext_getElem <;> simp
  have clean (j : ℕ) : (S j)[work 10 ↦ unary M][work 8 ↦ []] = S j := by
    funext x
    by_cases h : x = work 10 <;> by_cases h' : x = work 8 <;>
      simp [S,slotState,Function.update_apply,h,h']
  rw [clean 0, clean M, Finset.sum_const, Finset.card_range, smul_eq_mul] at b
  rw [eq]
  exact b.congr rfl (by omega)

theorem seedSlots_runs (s : Store Reg) (M : ℕ) (hist : List Bool) :
    RunsLE seedSlots (slotState s M List.nil hist 0)
      (slotState s M (List.ofFn (fun _ : Fin M => 1)) hist 0) (M*3+M+2) :=
  (seedSlots_exact s M hist).le le_rfl

def saveSlots : Flow Reg :=
  .seq (copyWord (work 4) (work 5) (work 6) (work 8))
    (bumpFlow (work 4) (work 6) (work 7) (work 8) (work 9))

def saveTicks {M : ℕ} (m : Fin M → ℕ) (k : Fin M) :=
  let xs := List.ofFn m
  3*(xs.sum+M)+3 + (2*seekTicks xs k.val+k.val+2)

theorem saveTicks_le {M : ℕ} (m : Fin M → ℕ) (k : Fin M) :
    let S := (List.ofFn m).sum
    saveTicks m k ≤ 3*(S+M)+3 + (2*(k.val*(2*S+3+1)+k.val+2)+k.val+2) := by
  have := seekTicks_le (List.ofFn m) k.val
  dsimp only [saveTicks]
  omega

theorem saveSlots_exact (s : Store Reg) {M : ℕ} (m : Fin M → ℕ) (k : Fin M) (hist : List Bool) :
    let xs := List.ofFn m
    Runs saveSlots (slotState s M xs hist k.val)
      (slotState s M (List.ofFn (VertexCoverMoments.bump m k)) (ulist xs ++ hist) 0)
      (saveTicks m k) := by
  let xs := List.ofFn m
  let v := slotState s M xs hist k.val
  have cp := copyWord_runs (A := work 4) (B := work 5) (T := work 6) (T' := work 8)
    (by decide) (s := v) rfl rfl
  rw [show v (work 4) = ulist xs from rfl,show v (work 5) = hist from rfl,
    length_ulist,show xs.length = M from List.length_ofFn] at cp
  have b := bumpFlow_exact (Cn := work 4) (Cn' := work 6) (N := work 7)
    (N' := work 8) (T := work 9) (by decide) xs k.val
    (by simp [xs]) (s := v[work 5 ↦ ulist xs ++ hist]) rfl rfl rfl rfl rfl
  refine (cp.seq b).congr ?_ rfl
  funext x
  by_cases h : x = work 4
  · subst x; simp [xs,slotState,Child.bump_slots]
  by_cases h' : x = work 5
  · subst x; rfl
  by_cases h'' : x = work 7
  · subst x; rfl
  simp [v,slotState,Function.update_apply,h,h',h'']

theorem saveSlots_runs (s : Store Reg) {M : ℕ} (m : Fin M → ℕ) (k : Fin M) (hist : List Bool) :
    let xs := List.ofFn m
    RunsLE saveSlots (slotState s M xs hist k.val)
      (slotState s M (List.ofFn (VertexCoverMoments.bump m k)) (ulist xs ++ hist) 0)
      (3*(xs.sum+M)+3 + (2*(k.val*(2*xs.sum+3+1)+k.val+2)+k.val+2)) := by
  exact (saveSlots_exact s m k hist).le (saveTicks_le m k)

def restoreSlots : Flow Reg :=
  .seq (dropAll (work 4)) <|
  .seq (times (work 10) (work 8) (transferRun (work 5) (work 6) (work 9)))
    (times (work 10) (work 8) (transferRun (work 6) (work 4) (work 9)))

def restoreTicks {M : ℕ} (m : Fin M → ℕ) :=
  let xs := List.ofFn m
  xs.sum+1+M+1 + 2*seekTicks xs M

theorem restoreTicks_le {M : ℕ} (m : Fin M → ℕ) :
    let S := (List.ofFn m).sum
    restoreTicks m ≤ S+1+M+1 + 2*(M*(2*S+3+1)+M+2) := by
  have := seekTicks_le (List.ofFn m) M
  dsimp only [restoreTicks]
  omega

theorem restoreSlots_exact (s : Store Reg) {M : ℕ} (m : Fin M → ℕ) (k : Fin M)
    (hist : List Bool) :
    let xs := List.ofFn m
    Runs restoreSlots
      (slotState s M (List.ofFn (VertexCoverMoments.bump m k)) (ulist xs ++ hist) 0)
      (slotState s M xs hist 0)
      (restoreTicks m) := by
  let xs := List.ofFn m
  let ys := List.ofFn (VertexCoverMoments.bump m k)
  let v := slotState s M ys (ulist xs ++ hist) 0
  let u := v[work 4 ↦ List.nil]
  have a1 := dropAll_eq (A := work 4) (ulist ys) (s := v) rfl
  have hx : xs.length = M := List.length_ofFn
  have hy : ys.sum = xs.sum+1 := by
    unfold ys
    rw [← Child.bump_slots,sum_bump (by simp)]
  rw [length_ulist,hy,show ys.length = M from List.length_ofFn] at a1
  have a2 := seek_exact (C := work 5) (C' := work 6) (I := work 10) (I' := work 8)
    (T := work 9) (by decide) xs M hx.ge hist List.nil (s := u) rfl rfl rfl
  rw [List.drop_of_length_le hx.le,List.take_of_length_le hx.le,ulist_nil,
    List.nil_append,List.append_nil] at a2
  let l := u[work 5 ↦ hist][work 6 ↦ ulist xs.reverse][work 10 ↦ unary M][work 8 ↦ List.nil]
  have hr : xs.reverse.length = M := by simp [hx]
  have a3 := seek_exact (C := work 6) (C' := work 4) (I := work 10) (I' := work 8)
    (T := work 9) (by decide) xs.reverse M hr.ge List.nil List.nil (s := l) (by rw [List.append_nil]; rfl) rfl rfl
  rw [List.drop_of_length_le hr.le,List.take_of_length_le hr.le,List.reverse_reverse,
    ulist_nil,List.append_nil,List.append_nil] at a3
  have clean (q : Store Reg) (h : q (work 10) = unary M) (h' : q (work 8) = List.nil) :
      q[work 10 ↦ unary M][work 8 ↦ List.nil] = q := by
    rw [← h,Function.update_eq_self,← h',Function.update_eq_self]
  rw [clean u rfl rfl] at a2
  rw [clean l rfl rfl] at a3
  have clock : seekTicks xs.reverse M = seekTicks xs M := by
    unfold seekTicks
    rw [List.take_of_length_le hr.le,List.take_of_length_le hx.le,List.sum_reverse]
  rw [clock] at a3
  refine (a1.seq (a2.seq a3)).congr ?_ (by dsimp only [restoreTicks,xs]; omega)
  funext x
  by_cases h : x = work 4
  · subst x; rfl
  by_cases h' : x = work 5
  · subst x; rfl
  by_cases h'' : x = work 6
  · subst x; rfl
  by_cases h8 : x = work 8
  · subst x; rfl
  by_cases h10 : x = work 10
  · subst x; rfl
  simp [l,u,v,slotState,Function.update_apply,h,h',h'',h8,h10]

theorem restoreSlots_runs (s : Store Reg) {M : ℕ} (m : Fin M → ℕ) (k : Fin M)
    (hist : List Bool) :
    let xs := List.ofFn m
    RunsLE restoreSlots
      (slotState s M (List.ofFn (VertexCoverMoments.bump m k)) (ulist xs ++ hist) 0)
      (slotState s M xs hist 0)
      (xs.sum+1+M+1 + 2*(M*(2*xs.sum+3+1)+M+2)) := by
  exact (restoreSlots_exact s m k hist).le (restoreTicks_le m)

theorem withSlot_runs (s t : Store Reg) {M : ℕ} (m : Fin M → ℕ) (k : Fin M)
    (hist : List Bool) {body : Flow Reg} {cost : ℕ}
    (child : RunsLE body
      (slotState s M (List.ofFn (VertexCoverMoments.bump m k)) (ulist (List.ofFn m) ++ hist) 0)
      (slotState t M (List.ofFn (VertexCoverMoments.bump m k)) (ulist (List.ofFn m) ++ hist) 0)
      cost) :
    let xs := List.ofFn m
    RunsLE (.seq saveSlots (.seq body restoreSlots)) (slotState s M xs hist k.val)
      (slotState t M xs hist 0)
      (cost + 4*(M*(2*xs.sum+4)+M+2) + 4*(xs.sum+M) + M + 7) := by
  have h := Nat.mul_le_mul_right (2*(List.ofFn m).sum+4) k.isLt.le
  refine ((saveSlots_runs s m k hist).seq
    (child.seq (restoreSlots_runs t m k hist))).mono ?_
  simp only [Nat.add_assoc,show 3+1 = (4 : ℕ) from rfl] at *
  omega

end HasseCounting.Stack.SampleSweep
