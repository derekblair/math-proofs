import Mathlib

namespace ObservableRecurrence

variable {V : Type*} [AddCommGroup V] [Module ℤ V]

/-- A small invariant row spans the defect of the observable recurrence. -/
theorem invisible_of_span (A : Module.End ℤ V) (o : V →ₗ[ℤ] ℤ) (r : V)
    (h : (A^4) r = -r - (2:ℤ) • A r + (A^2) r + (2:ℤ) • (A^3) r)
    (h0 : o r = 0) (h1 : o (A r) = 0)
    (h2 : o ((A^2) r) = 0) (h3 : o ((A^3) r) = 0) :
    ∀ n : ℕ, o ((A^n) r) = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < 4
    · interval_cases n <;>
        first | simpa using h0 | simpa using h1 | simpa using h2 | simpa using h3
    · let k := n-4
      have nk : k+4=n := by dsimp [k]; omega
      have u := congrArg (fun x => o ((A^k) x)) h
      simp only [map_add,map_sub,map_neg,map_zsmul, zsmul_eq_mul, ← Module.End.mul_apply,
        ← pow_add, ← pow_succ] at u
      rw [← nk, u]
      rw [ih k (by omega), ih (k+1) (by omega), ih (k+2) (by omega),
        ih (k+3) (by omega)]
      norm_num

/-- Observable eighth-order remainder from the central winding sequence. -/
def recurrenceResidue (A : Module.End ℤ V) (v : V) : V :=
  (A^8) v + v + (2:ℤ) • A v + (3:ℤ) • (A^2) v + (A^3) v -
    (A^4) v - (4:ℤ) • (A^5) v - (2:ℤ) • (A^6) v - (A^7) v

theorem discharge (A : Module.End ℤ V) (o : V →ₗ[ℤ] ℤ) (v : V)
    (h : ∀ n : ℕ, o ((A^n) (recurrenceResidue A v)) = 0) (n : ℕ) :
    o ((A^(n+8)) v) =
    -o ((A^n) v) - 2 * o ((A^(n+1)) v) - 3 * o ((A^(n+2)) v)
     - o ((A^(n+3)) v) + o ((A^(n+4)) v) + 4 * o ((A^(n+5)) v)
      + 2 * o ((A^(n+6)) v) + o ((A^(n+7)) v) := by
  have z := h n
  simp only [recurrenceResidue,map_add,map_sub,map_zsmul,zsmul_eq_mul,
    ← Module.End.mul_apply, ← pow_add, ← pow_succ] at z
  norm_num at z
  linarith

#print axioms invisible_of_span
#print axioms discharge
end ObservableRecurrence

namespace FiniteTransferCertificate
abbrev V := Fin 108 → ℤ
def rows : Array (List (Fin 108 × ℤ)) := #[
  [(4, 1)],
  [(71, 1), (95, 1)],
  [(0, 1), (72, 1)],
  [(1, 1), (58, 1)],
  [(2, 1), (59, 1)],
  [(60, 1), (105, 1)],
  [(107, 1)],
  [(9, 1)],
  [(7, 1), (74, 1)],
  [(8, 1), (61, 1)],
  [(12, 1)],
  [(10, 1), (75, 1)],
  [(11, 1), (62, 1)],
  [(76, 1), (98, 1)],
  [(13, 1), (63, 1)],
  [(17, 1)],
  [(15, 1), (77, 1)],
  [(16, 1), (64, 1)],
  [(18, 1), (41, 1), (78, 1)],
  [(20, 1), (42, 1)],
  [(19, 1), (43, 1)],
  [(21, 1), (44, 1), (79, 1)],
  [(23, 1), (99, 1)],
  [(22, 1), (45, 1)],
  [(24, 1), (46, 1)],
  [(48, 1)],
  [(49, 1)],
  [(50, 1)],
  [(51, 1)],
  [(103, 1)],
  [(53, 1)],
  [(54, 1)],
  [(56, 1)],
  [(57, 1)],
  [(3, 1), (6, 1), (71, 1), (95, 1)],
  [(0, 1), (4, 1), (72, 1), (97, 1)],
  [(5, 1), (73, 1), (96, 1), (107, 1)],
  [(7, 1), (9, 1), (74, 1)],
  [(10, 1), (12, 1), (75, 1)],
  [(14, 1), (76, 1), (98, 1)],
  [(15, 1), (17, 1), (77, 1)],
  [(18, 1), (78, 1)],
  [(20, 1)],
  [(19, 1)],
  [(21, 1), (79, 1)],
  [(22, 1)],
  [(24, 1)],
  [(47, 1)],
  [(25, 1), (48, 1), (68, 1)],
  [(27, 1), (50, 1)],
  [(26, 1), (49, 1)],
  [(28, 1), (51, 1), (69, 1)],
  [(29, 1), (103, 1)],
  [(30, 1), (53, 1)],
  [(31, 1), (54, 1), (70, 1)],
  [(32, 1), (56, 1)],
  [(55, 1), (104, 1)],
  [(33, 1), (57, 1)],
  [(1, 1), (3, 1), (34, 1), (58, 1), (107, 1)],
  [(2, 1), (4, 1), (6, 1), (35, 1), (59, 1)],
  [(5, 1), (36, 1), (60, 1), (97, 1), (105, 1)],
  [(8, 1), (9, 1), (37, 1), (61, 1)],
  [(11, 1), (12, 1), (38, 1), (62, 1)],
  [(13, 1), (14, 1), (39, 1), (63, 1)],
  [(16, 1), (17, 1), (40, 1), (64, 1)],
  [(65, 1)],
  [(66, 1)],
  [(67, 1)],
  [(26, 1), (27, 1), (49, 1), (50, 1)],
  [(29, 1), (52, 1), (102, 1), (103, 1)],
  [(32, 1), (55, 1), (56, 1), (104, 1)],
  [(34, 1), (58, 1)],
  [(35, 1), (59, 1)],
  [(36, 1), (60, 1)],
  [(37, 1), (61, 1)],
  [(38, 1), (62, 1)],
  [(39, 1), (63, 1)],
  [(40, 1), (64, 1)],
  [(19, 1), (20, 1)],
  [(22, 1), (23, 1)],
  [(41, 1), (78, 1)],
  [(43, 1)],
  [(44, 1), (79, 1)],
  [(99, 1)],
  [(46, 1)],
  [(47, 1)],
  [(71, 1)],
  [(72, 1)],
  [(74, 1)],
  [(75, 1)],
  [(76, 1)],
  [(77, 1)],
  [(42, 1), (43, 1)],
  [(45, 1), (99, 1)],
  [(47, 1)],
  [(3, 1)],
  [(5, 1)],
  [(6, 1)],
  [(14, 1)],
  [(23, 1)],
  [(42, 1)],
  [(45, 1)],
  [(52, 1)],
  [(52, 1), (102, 1)],
  [(55, 1)],
  [(73, 1), (96, 1)],
  [(73, 1)],
  [(97, 1)],
]
def initVec : Array ℤ := #[1,1,1,1,1,1,1,1,2,3,1,1,2,1,1,1,1,2,3,1,2,1,1,1,3,1,1,1,1,1,1,1,1,1,1,2,1,3,2,1,2,2,1,1,1,1,2,1,3,2,1,2,1,1,2,1,1,2,2,3,1,6,3,1,4,1,1,1,3,1,2,1,2,1,4,2,1,2,2,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0]
def suffixVec : Array ℤ := #[3,3,4,4,5,3,3,3,4,5,2,3,3,0,0,2,3,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,3,2,4,2,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,5,3,6,4,0,3,0,0,0,0,0,0,3,3,2,3,2,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,2,6,0,0,0,0,0,0,0,3,0,5]

def dotSparse (ls : List (Fin 108 × ℤ)) (v : V) : ℤ :=
  ls.foldr (fun p acc => p.2 * v p.1 + acc) 0

theorem sparse_add (ls : List (Fin 108 × ℤ)) (v w : V) :
    dotSparse ls (v+w) = dotSparse ls v + dotSparse ls w := by
  induction ls with
  | nil => simp [dotSparse]
  | cons p ps ih =>
    simp only [dotSparse, List.foldr_cons] at ih ⊢
    rw [ih]
    simp only [Pi.add_apply, mul_add]
    ring

theorem sparse_smul (ls : List (Fin 108 × ℤ)) (c : ℤ) (v : V) :
    dotSparse ls (c • v) = c • dotSparse ls v := by
  induction ls with
  | nil => simp [dotSparse]
  | cons p ps ih =>
    simp only [dotSparse, List.foldr_cons] at ih ⊢
    rw [ih]
    simp only [Pi.smul_apply, zsmul_eq_mul]
    ring

def readRow (i : Fin 108) : List (Fin 108 × ℤ) := rows[i.val]?.getD []
def A : Module.End ℤ V where
  toFun v i := dotSparse (readRow i) v
  map_add' v w := by funext i; exact sparse_add _ _ _
  map_smul' c v := by funext i; exact sparse_smul _ _ _

def suffixList : List (Fin 108 × ℤ) :=
  (List.finRange 108).map (fun i => (i, suffixVec[i.val]?.getD 0))

def o : V →ₗ[ℤ] ℤ where
  toFun := dotSparse suffixList
  map_add' := sparse_add _
  map_smul' := sparse_smul _

def init : V := fun i => initVec[i.val]?.getD 0
def remVector : V := ObservableRecurrence.recurrenceResidue A init

def vectorAtPoint (j : Fin 108) : Prop :=
  ((A^4) remVector) j =
    (-remVector - (2:ℤ) • A remVector + (A^2) remVector + (2:ℤ) • (A^3) remVector) j

instance (j : Fin 108) : Decidable (vectorAtPoint j) := by
  unfold vectorAtPoint
  infer_instance

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
theorem span_certificate : ∀ j : Fin 108, vectorAtPoint j := by
  decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
theorem obs_certificate : o remVector = 0 ∧ o (A remVector) = 0 ∧
    o ((A^2) remVector) = 0 ∧ o ((A^3) remVector) = 0 := by
  decide

theorem center_recurrence (n : ℕ) :
    o ((A^(n+8)) init) =
    -o ((A^n) init) - 2 * o ((A^(n+1)) init) - 3 * o ((A^(n+2)) init)
     - o ((A^(n+3)) init) + o ((A^(n+4)) init) + 4 * o ((A^(n+5)) init)
      + 2 * o ((A^(n+6)) init) + o ((A^(n+7)) init) := by
  have h := obs_certificate
  have hs : (A^4) remVector =
      -remVector - (2:ℤ) • A remVector + (A^2) remVector + (2:ℤ) • (A^3) remVector :=
    funext span_certificate
  exact ObservableRecurrence.discharge A o init
    (ObservableRecurrence.invisible_of_span A o remVector hs h.1 h.2.1 h.2.2.1 h.2.2.2) n

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
theorem initial_certificate :
    (List.range 8).map (fun n => o ((A^n) init)) =
      [221,555,1366,3361,8296,20451,50413,124295] := by
  decide

#print axioms span_certificate
#print axioms obs_certificate
#print axioms center_recurrence
#print axioms initial_certificate
end FiniteTransferCertificate

