import HasseALU
import HasseUnaryFlow

/-! Word arithmetic in flows. The signed arithmetic unit runs as a routine
call on seven stacks of the caller. Addition, subtraction, negation and
multiplication consume their operand words and leave the encoded exact
result. Further flows move and copy words, lay down constant words of a
width given in unary, count and multiply in words, and multiply a word by the
product of the factorials of a unary list. -/
namespace HasseCounting.Stack

/-! ### Finite routine states -/

namespace Routines

deriving instance Fintype for RippleState
deriving instance Fintype for MulState
deriving instance Fintype for MulPhase
deriving instance Fintype for SignState

end Routines

/-! ### Renamed code avoids the stacks outside the image -/

section Avoid

variable {K K' L L' : Type} [DecidableEq K']

theorem Code.avoids_mount (κ : K → K') (g : L → L') {A : K'} (h : ∀ k, κ k ≠ A)
    (c : Code K L) : (c.mount κ g).avoids A = true := by
  induction c with
  | jump l => rfl
  | halt => rfl
  | put k b q ih => simp [Code.mount,Code.avoids,h k,ih]
  | take k f ih => simp [Code.mount,Code.avoids,h k,ih]

/-- A call of a routine renamed away from `A`, followed by flows that avoid `A`,
avoids `A`. -/
theorem Flow.avoids_call {S E : Type} [Fintype S] [Fintype E] {r : Routine K S E} {κ : K → K'}
    {A : K'} (h : ∀ k, κ k ≠ A) (s₀ : S) {k : E → Flow K'} (hk : ∀ e, (k e).Avoids A) :
    (Flow.call (r.onto κ) s₀ k).Avoids A :=
  ⟨fun s => Code.avoids_mount κ id h (r s),hk⟩

end Avoid

namespace Arith
open Routines

variable {K : Type} [DecidableEq K]

local notation:max s "[" k " ↦ " v "]" => Function.update s k v

/-! ### The arithmetic unit on the caller's stacks -/

/-- Seven stacks of the caller that hold the registers of the arithmetic unit:
the two operands, the output, and the factor, saved, result and quotient
scratch registers. -/
structure Wiring (K : Type) where
  lhs : K
  rhs : K
  out : K
  factor : K
  saved : K
  result : K
  quo : K

/-- The stacks of a wiring, in a fixed order. -/
def Wiring.list (u : Wiring K) : List K := [u.lhs,u.rhs,u.out,u.factor,u.saved,u.result,u.quo]

/-- Where each register of the arithmetic unit lies. -/
def Wiring.map (u : Wiring K) : Alu → K
  | .factor => u.factor
  | .operand => u.rhs
  | .acc => u.out
  | .saved => u.saved
  | .result => u.result
  | .other none => u.quo
  | .other (some ()) => u.lhs

/-- A wiring on distinct stacks is a renaming. -/
def Wiring.rename (u : Wiring K) (h : u.list.Nodup) : Rename Alu K where
  map := u.map
  inv k := if k = u.lhs then some (.other (some ())) else if k = u.rhs then some .operand else
    if k = u.out then some .acc else if k = u.factor then some .factor else
    if k = u.saved then some .saved else if k = u.result then some .result else
    if k = u.quo then some (.other none) else none
  inv_map x := by
    have h' := h
    simp only [Wiring.list] at h'
    nodup_ne h'
    rcases x with _ | _ | _ | _ | _ | _ | ⟨⟨⟩⟩ <;> simp [*, Wiring.map]
  map_inv := by
    intro k x e
    split_ifs at e <;> cases e <;> simp_all [Wiring.map]

theorem Wiring.embed_alu (u : Wiring K) (h : u.list.Nodup) (S : Store K)
    (l r o f sv t q : List Bool) :
    (u.rename h).embed S (alu l r o f sv t q) =
      S[u.lhs ↦ l][u.rhs ↦ r][u.out ↦ o][u.factor ↦ f][u.saved ↦ sv][u.result ↦ t][u.quo ↦ q] := by
  have h' := h
  simp only [Wiring.list] at h'
  nodup_ne h'
  funext k
  simp only [Rename.embed,Wiring.rename]
  split_ifs <;> simp_all

/-! ### Arithmetic flows -/

/-- Add the operand words into the output word. -/
def addFlow (u : Wiring K) : Flow K := .call ((ripplePass id).onto u.map) (.run false) fun _ => .nop

/-- Subtract the right operand word from the left one into the output word. -/
def subFlow (u : Wiring K) : Flow K := .call ((ripplePass (!·)).onto u.map) (.run true) fun _ => .nop

/-- Negate the left operand word into the output word. -/
def negFlow (u : Wiring K) : Flow K := .call (negPass.onto u.map) (.run true) fun _ => .nop

/-- Multiply the operand words into the output word. -/
def mulFlow (u : Wiring K) : Flow K := .call (mulPass.onto u.map) .load fun _ => .nop

/-- Run `p` if the left operand word is negative and `q` otherwise. -/
def signFlow (u : Wiring K) (p q : Flow K) : Flow K :=
  .call (signPass.onto u.map) (.look false) fun b => if b then p else q

/-- A store of the unit placed by a wiring, whose four scratch registers agree
with the caller's stacks, is the caller's store with the operand and output
stacks replaced. -/
theorem Wiring.embed_of (u : Wiring K) (h : u.list.Nodup) (s : Store K)
    {l r o f sv t q : List Bool} (hf : s u.factor = f) (hs : s u.saved = sv)
    (ht : s u.result = t) (hq : s u.quo = q) :
    (u.rename h).embed s (alu l r o f sv t q) = s[u.lhs ↦ l][u.rhs ↦ r][u.out ↦ o] := by
  have h' := h
  simp only [Wiring.list] at h'
  nodup_ne h'
  rw [u.embed_alu h]
  funext k
  chain_at k [u.lhs,u.rhs,u.out,u.factor,u.saved,u.result,u.quo]

theorem addFlow_runs (u : Wiring K) (h : u.list.Nodup) (w : ℕ) (a b : ℤ) {s : Store K}
    (hl : s u.lhs = enc w a) (hr : s u.rhs = enc w b) (ho : s u.out = [])
    (hs : s u.saved = []) :
    Runs (addFlow u) s (s[u.lhs ↦ []][u.rhs ↦ []][u.out ↦ enc w (a+b)]) (2*w+2) := by
  have h' := h
  simp only [Wiring.list] at h'
  nodup_ne h'
  have tr := Routine.onto_trace (u.rename h) (ripplePass id) s
    (add_trace w a b (s u.factor) (s u.result) (s u.quo))
  rw [u.embed_of h s rfl hs rfl rfl,u.embed_of h s rfl hs rfl rfl] at tr
  have e0 : s[u.lhs ↦ enc w a][u.rhs ↦ enc w b][u.out ↦ []] = s := by
    funext k
    chain_at k [u.lhs,u.rhs,u.out]
  rw [e0] at tr
  exact (Runs.call (k := fun _ => .nop) tr Runs.nop).congr rfl rfl

theorem subFlow_runs (u : Wiring K) (h : u.list.Nodup) (w : ℕ) (a b : ℤ) {s : Store K}
    (hl : s u.lhs = enc w a) (hr : s u.rhs = enc w b) (ho : s u.out = [])
    (hs : s u.saved = []) :
    Runs (subFlow u) s (s[u.lhs ↦ []][u.rhs ↦ []][u.out ↦ enc w (a-b)]) (2*w+2) := by
  have h' := h
  simp only [Wiring.list] at h'
  nodup_ne h'
  have tr := Routine.onto_trace (u.rename h) (ripplePass (!·)) s
    (sub_trace w a b (s u.factor) (s u.result) (s u.quo))
  rw [u.embed_of h s rfl hs rfl rfl,u.embed_of h s rfl hs rfl rfl] at tr
  have e0 : s[u.lhs ↦ enc w a][u.rhs ↦ enc w b][u.out ↦ []] = s := by
    funext k
    chain_at k [u.lhs,u.rhs,u.out]
  rw [e0] at tr
  exact (Runs.call (k := fun _ => .nop) tr Runs.nop).congr rfl rfl

theorem negFlow_runs (u : Wiring K) (h : u.list.Nodup) (w : ℕ) (a : ℤ) {s : Store K}
    (hl : s u.lhs = enc w a) (ho : s u.out = []) (hs : s u.saved = []) :
    Runs (negFlow u) s (s[u.lhs ↦ []][u.out ↦ enc w (-a)]) (2*w+2) := by
  have h' := h
  simp only [Wiring.list] at h'
  nodup_ne h'
  have tr := Routine.onto_trace (u.rename h) negPass s
    (neg_trace w a (s u.rhs) (s u.factor) (s u.result) (s u.quo))
  rw [u.embed_of h s rfl hs rfl rfl,u.embed_of h s rfl hs rfl rfl] at tr
  have e0 : s[u.lhs ↦ enc w a][u.rhs ↦ s u.rhs][u.out ↦ []] = s := by
    funext k
    chain_at k [u.lhs,u.rhs,u.out]
  have e1 : s[u.lhs ↦ []][u.rhs ↦ s u.rhs][u.out ↦ enc w (-a)] =
      s[u.lhs ↦ []][u.out ↦ enc w (-a)] := by
    funext k
    chain_at k [u.lhs,u.rhs,u.out]
  rw [e0,e1] at tr
  exact (Runs.call (k := fun _ => .nop) tr Runs.nop).congr rfl rfl

theorem mulFlow_runs (u : Wiring K) (h : u.list.Nodup) (w : ℕ) (a b : ℤ) {s : Store K}
    (hl : s u.lhs = enc w a) (hr : s u.rhs = enc w b) (ho : s u.out = [])
    (hf : s u.factor = []) (hs : s u.saved = []) (ht : s u.result = []) (hq : s u.quo = []) :
    Runs (mulFlow u) s (s[u.lhs ↦ []][u.rhs ↦ []][u.out ↦ enc w (a*b)]) (mulCost w) := by
  have h' := h
  simp only [Wiring.list] at h'
  nodup_ne h'
  have tr := Routine.onto_trace (u.rename h) mulPass s (mul_trace w a b)
  rw [u.embed_of h s hf hs ht hq,u.embed_of h s hf hs ht hq] at tr
  have e0 : s[u.lhs ↦ enc w a][u.rhs ↦ enc w b][u.out ↦ []] = s := by
    funext k
    chain_at k [u.lhs,u.rhs,u.out]
  rw [e0] at tr
  exact (Runs.call (k := fun _ => .nop) tr Runs.nop).congr rfl rfl

theorem signFlow_runs (u : Wiring K) (h : u.list.Nodup) (w : ℕ) (a : ℤ) (lo : -2^w ≤ a)
    (hi : a < 2^w) {p q : Flow K} {s t : Store K} {c : ℕ} (hl : s u.lhs = enc (w+1) a)
    (hs : s u.saved = []) (hpq : Runs (if decide (a < 0) then p else q) s t c) :
    Runs (signFlow u p q) s t (2*w+4+c) := by
  have h' := h
  simp only [Wiring.list] at h'
  nodup_ne h'
  have tr := Routine.onto_trace (u.rename h) signPass s
    (sign_enc_trace w a lo hi (s u.rhs) (s u.out) (s u.factor) (s u.result) (s u.quo))
  rw [u.embed_of h s rfl hs rfl rfl] at tr
  have e0 : s[u.lhs ↦ enc (w+1) a][u.rhs ↦ s u.rhs][u.out ↦ s u.out] = s := by
    funext k
    chain_at k [u.lhs,u.rhs,u.out]
  rw [e0] at tr
  exact Runs.call tr hpq

/-! ### Moving and copying words -/

/-- Move the word on `A` onto `B` in the same order, through the empty `T`. -/
def moveWord (A B T : K) : Flow K := .seq (moveAll A T) (moveAll T B)

theorem moveWord_runs {A B T : K} (h : [A,B,T].Nodup) (x : List Bool) {s : Store K}
    (hA : s A = x) (hT : s T = []) :
    Runs (moveWord A B T) s (s[A ↦ []][B ↦ x ++ s B]) (2*x.length+2) := by
  have h' := h
  nodup_ne h'
  have c1 := moveAll_eq (by assumption : A ≠ T) x hA
  have c2 := moveAll_eq (s := s[A ↦ []][T ↦ x.reverse ++ s T]) (by assumption : T ≠ B)
    x.reverse (by simp [hT])
  refine (c1.seq c2).congr ?_ (by simp; omega)
  funext k
  chain_at k [A,B,T]

/-- Copy the word on `A` onto `B` in the same order, through the empty `T` and `T'`. -/
def copyWord (A B T T' : K) : Flow K := .seq (copyAll A T T') (moveAll T B)

theorem copyWord_runs {A B T T' : K} (h : [A,B,T,T'].Nodup) {s : Store K} (hT : s T = [])
    (hT' : s T' = []) :
    Runs (copyWord A B T T') s (s[B ↦ s A ++ s B]) (3*(s A).length+3) := by
  have h' := h
  nodup_ne h'
  have c1 := copyAll_runs (X := A) (Y := T) (T := T') (by assumption) (by assumption)
    (by assumption) hT'
  have c2 := moveAll_eq (s := s[T ↦ (s A).reverse ++ s T]) (by assumption : T ≠ B)
    (s A).reverse (by simp [hT])
  refine (c1.seq c2).congr ?_ (by simp; omega)
  funext k
  chain_at k [B,T]

/-! ### Constant words -/

theorem bits_zero (w : ℕ) : bits w 0 = List.replicate w false := by
  induction w with
  | zero => rfl
  | succ w ih => simp [bits,ih,List.replicate_succ]

theorem enc_zero (w : ℕ) : enc w 0 = List.replicate w false := by
  simp [enc,bits_zero]

theorem enc_one (w : ℕ) : enc (w+1) 1 = true :: List.replicate w false := by
  have : ((1 : ℤ) % 2^(w+1)).toNat = 1 := by
    rw [Int.emod_eq_of_lt (by norm_num) (by
      have := Nat.one_lt_two_pow_iff.mpr (Nat.succ_ne_zero w)
      exact_mod_cast this)]
    rfl
  simp [enc,this,bits,bits_zero]

/-- Push `w` zero bits on `A`, for the unary width `w` on `W`. -/
def zeroWord (W W' A : K) : Flow K := times W W' (put A false)

theorem zeroWord_runs {W W' A : K} (h : [W,W',A].Nodup) (w : ℕ) {s : Store K}
    (hW : s W = unary w) (hW' : s W' = []) :
    Runs (zeroWord W W' A) s (s[A ↦ List.replicate w false ++ s A]) (3*w+2) := by
  have h' := h
  nodup_ne h'
  have av : ∀ Z, A ≠ Z → (put A false).Avoids Z := fun Z hZ => by
    simp [put,Flow.Avoids,Code.avoids,hZ]
  have c := times_runs (I := W) (I' := W') (by assumption) (av _ (by assumption))
    (av _ (by assumption)) w (fun j => s[A ↦ List.replicate j false ++ s A]) (fun _ => 1)
    (fun j _ => (put_runs A false _).congr (by simp [List.replicate_succ]) rfl)
  have e0 : (s[A ↦ List.replicate 0 false ++ s A])[W ↦ unary w][W' ↦ []] = s := by
    funext k
    chain_at k [A,W,W']
  have e1 : (s[A ↦ List.replicate w false ++ s A])[W ↦ unary w][W' ↦ []] =
      s[A ↦ List.replicate w false ++ s A] := by
    funext k
    chain_at k [A,W,W']
  rw [e0,e1] at c
  refine c.congr rfl ?_
  simp
  omega

/-- Push the word of `1` of width `w+1` on the empty `A`. -/
def oneWord (W W' A : K) : Flow K := .seq (zeroWord W W' A) (.seq (drop A) (put A true))

theorem oneWord_runs {W W' A : K} (h : [W,W',A].Nodup) (w : ℕ) {s : Store K}
    (hW : s W = unary (w+1)) (hW' : s W' = []) (hA : s A = []) :
    Runs (oneWord W W' A) s (s[A ↦ enc (w+1) 1]) (3*w+7) := by
  have c := (zeroWord_runs h (w+1) hW hW').seq ((drop_runs A _).seq (put_runs A true _))
  refine c.congr ?_ (by omega)
  funext k
  simp only [Function.update_apply]
  split_ifs <;> simp [hA,enc_one,List.replicate_succ]

/-! ### Avoided stacks -/

omit [DecidableEq K] in
theorem Wiring.map_ne (u : Wiring K) {Z : K} (hZ : Z ∉ u.list) (x : Alu) : u.map x ≠ Z := by
  simp only [Wiring.list,List.mem_cons,List.not_mem_nil,or_false,not_or] at hZ
  obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩ := hZ
  rcases x with _ | _ | _ | _ | _ | _ | ⟨⟨⟩⟩ <;> simp [Wiring.map] <;> intro e <;> simp_all

theorem addFlow_avoids (u : Wiring K) {Z : K} (hZ : Z ∉ u.list) : (addFlow u).Avoids Z :=
  Flow.avoids_call (u.map_ne hZ) _ fun _ => trivial

theorem mulFlow_avoids (u : Wiring K) {Z : K} (hZ : Z ∉ u.list) : (mulFlow u).Avoids Z :=
  Flow.avoids_call (u.map_ne hZ) _ fun _ => trivial

theorem moveWord_avoids {A B T Z : K} (hA : A ≠ Z) (hB : B ≠ Z) (hT : T ≠ Z) :
    (moveWord A B T).Avoids Z := by
  simp [moveWord,moveAll,allCode,Flow.Avoids,Code.avoids,hA,hB,hT]

theorem copyWord_avoids {A B T T' Z : K} (hA : A ≠ Z) (hB : B ≠ Z) (hT : T ≠ Z)
    (hT' : T' ≠ Z) : (copyWord A B T T').Avoids Z := by
  simp [copyWord,copyAll,forkAll,forkCode,moveAll,allCode,Flow.Avoids,Code.avoids,hA,hB,hT,hT']

/-! ### Counting and multiplying in words -/

/-- Add one to the word on `C`, with the word of `1` on `One`. -/
def incrFlow (u : Wiring K) (One C T T' : K) : Flow K :=
  .seq (moveWord C u.lhs T) (.seq (copyWord One u.rhs T T') (.seq (addFlow u) (moveWord u.out C T)))

/-- The wiring's stacks are empty. -/
def Wiring.Clear (u : Wiring K) (s : Store K) : Prop := ∀ A ∈ u.list, s A = []

theorem incrFlow_runs (u : Wiring K) {One C T T' : K} (h : (One :: C :: T :: T' :: u.list).Nodup)
    (w : ℕ) (c : ℤ) {s : Store K} (hC : s C = enc w c) (hOne : s One = enc w 1)
    (hu : u.Clear s) (hT : s T = []) (hT' : s T' = []) :
    Runs (incrFlow u One C T T') s (s[C ↦ enc w (c+1)]) (9*w+9) := by
  have hl : s u.lhs = [] := hu _ (by simp [Wiring.list])
  have hr : s u.rhs = [] := hu _ (by simp [Wiring.list])
  have ho : s u.out = [] := hu _ (by simp [Wiring.list])
  have hsv : s u.saved = [] := hu _ (by simp [Wiring.list])
  have hu' : u.list.Nodup := (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp
    (List.nodup_cons.mp h).2).2).2).2
  have h' := h
  simp only [Wiring.list] at h'
  nodup_ne h'
  have c1 := moveWord_runs (A := C) (B := u.lhs) (T := T) (by nodup_intro) (enc w c) hC hT
  have c2 := copyWord_runs (A := One) (B := u.rhs) (T := T) (T' := T') (by nodup_intro)
    (s := s[C ↦ []][u.lhs ↦ enc w c ++ s u.lhs]) (by simp [*]) (by simp [*])
  have c3 := addFlow_runs u hu' w c 1
    (s := (s[C ↦ []][u.lhs ↦ enc w c ++ s u.lhs])[u.rhs ↦ (s[C ↦ []][u.lhs ↦ enc w c ++ s u.lhs]) One ++
      (s[C ↦ []][u.lhs ↦ enc w c ++ s u.lhs]) u.rhs]) (by simp [*]) (by simp [*]) (by simp [*])
    (by simp [*])
  have c4 := moveWord_runs (A := u.out) (B := C) (T := T) (by nodup_intro) (enc w (c+1))
    (s := ((s[C ↦ []][u.lhs ↦ enc w c ++ s u.lhs])[u.rhs ↦ (s[C ↦ []][u.lhs ↦ enc w c ++ s u.lhs]) One ++
      (s[C ↦ []][u.lhs ↦ enc w c ++ s u.lhs]) u.rhs])[u.lhs ↦ []][u.rhs ↦ []][u.out ↦ enc w (c+1)])
    (by simp) (by simp [*])
  refine (c1.seq (c2.seq (c3.seq c4))).congr ?_ ?_
  · funext k
    chain_at k [C,u.lhs,u.rhs,u.out,T]
  · simp [*,enc_length]
    omega

/-- Multiply the word on `Acc` by the word on `X`, which is restored. -/
def mulByFlow (u : Wiring K) (X Acc T T' : K) : Flow K :=
  .seq (moveWord Acc u.lhs T) (.seq (copyWord X u.rhs T T') (.seq (mulFlow u) (moveWord u.out Acc T)))

theorem mulByFlow_runs (u : Wiring K) {X Acc T T' : K}
    (h : (X :: Acc :: T :: T' :: u.list).Nodup) (w : ℕ) (x y : ℤ) {s : Store K}
    (hX : s X = enc w y) (hA : s Acc = enc w x) (hu : u.Clear s) (hT : s T = []) (hT' : s T' = []) :
    Runs (mulByFlow u X Acc T T') s (s[Acc ↦ enc w (x*y)]) (7*w+7+mulCost w) := by
  have hl : s u.lhs = [] := hu _ (by simp [Wiring.list])
  have hr : s u.rhs = [] := hu _ (by simp [Wiring.list])
  have ho : s u.out = [] := hu _ (by simp [Wiring.list])
  have hf : s u.factor = [] := hu _ (by simp [Wiring.list])
  have hsv : s u.saved = [] := hu _ (by simp [Wiring.list])
  have hres : s u.result = [] := hu _ (by simp [Wiring.list])
  have hq : s u.quo = [] := hu _ (by simp [Wiring.list])
  have hu' : u.list.Nodup := (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp
    (List.nodup_cons.mp h).2).2).2).2
  have h' := h
  simp only [Wiring.list] at h'
  nodup_ne h'
  have c1 := moveWord_runs (A := Acc) (B := u.lhs) (T := T) (by nodup_intro) (enc w x) hA hT
  have c2 := copyWord_runs (A := X) (B := u.rhs) (T := T) (T' := T') (by nodup_intro)
    (s := s[Acc ↦ []][u.lhs ↦ enc w x ++ s u.lhs]) (by simp [*]) (by simp [*])
  have c3 := mulFlow_runs u hu' w x y
    (s := (s[Acc ↦ []][u.lhs ↦ enc w x ++ s u.lhs])[u.rhs ↦ (s[Acc ↦ []][u.lhs ↦ enc w x ++ s u.lhs]) X ++
      (s[Acc ↦ []][u.lhs ↦ enc w x ++ s u.lhs]) u.rhs]) (by simp [*]) (by simp [*]) (by simp [*])
    (by simp [*]) (by simp [*]) (by simp [*]) (by simp [*])
  have c4 := moveWord_runs (A := u.out) (B := Acc) (T := T) (by nodup_intro) (enc w (x*y))
    (s := ((s[Acc ↦ []][u.lhs ↦ enc w x ++ s u.lhs])[u.rhs ↦ (s[Acc ↦ []][u.lhs ↦ enc w x ++ s u.lhs]) X ++
      (s[Acc ↦ []][u.lhs ↦ enc w x ++ s u.lhs]) u.rhs])[u.lhs ↦ []][u.rhs ↦ []][u.out ↦ enc w (x*y)])
    (by simp) (by simp [*])
  refine (c1.seq (c2.seq (c3.seq c4))).congr ?_ ?_
  · funext k
    chain_at k [Acc,u.lhs,u.rhs,u.out,T]
  · simp [*,enc_length]
    omega

theorem incrFlow_avoids (u : Wiring K) {One C T T' Z : K} (hZ : Z ∉ One :: C :: T :: T' :: u.list) :
    (incrFlow u One C T T').Avoids Z := by
  simp only [List.mem_cons,not_or] at hZ
  obtain ⟨h1,h2,h3,h4,hu⟩ := hZ
  exact ⟨moveWord_avoids (Ne.symm h2) (u.map_ne hu (.other (some ()))) (Ne.symm h3),
    copyWord_avoids (Ne.symm h1) (u.map_ne hu .operand) (Ne.symm h3) (Ne.symm h4),
    addFlow_avoids u hu,moveWord_avoids (u.map_ne hu .acc) (Ne.symm h2) (Ne.symm h3)⟩

theorem mulByFlow_avoids (u : Wiring K) {X Acc T T' Z : K} (hZ : Z ∉ X :: Acc :: T :: T' :: u.list) :
    (mulByFlow u X Acc T T').Avoids Z := by
  simp only [List.mem_cons,not_or] at hZ
  obtain ⟨h1,h2,h3,h4,hu⟩ := hZ
  exact ⟨moveWord_avoids (Ne.symm h2) (u.map_ne hu (.other (some ()))) (Ne.symm h3),
    copyWord_avoids (Ne.symm h1) (u.map_ne hu .operand) (Ne.symm h3) (Ne.symm h4),
    mulFlow_avoids u hu,moveWord_avoids (u.map_ne hu .acc) (Ne.symm h2) (Ne.symm h3)⟩

/-! ### Unary numbers as words -/

/-- Lay down on the empty `C` the word of the unary `n` on `N`, at the width
`w+1` given in unary on `W`. The unary `n` is restored. -/
def natWordFlow (u : Wiring K) (W W' N N' One C T T' : K) : Flow K :=
  .seq (zeroWord W W' C) (.seq (oneWord W W' One)
    (.seq (times N N' (incrFlow u One C T T')) (dropAll One)))

theorem natWordFlow_runs (u : Wiring K) {W W' N N' One C T T' : K}
    (h : (W :: W' :: N :: N' :: One :: C :: T :: T' :: u.list).Nodup) (w n : ℕ) {s : Store K}
    (hW : s W = unary (w+1)) (hW' : s W' = []) (hN : s N = unary n) (hN' : s N' = [])
    (hOne : s One = []) (hC : s C = []) (hu : u.Clear s) (hT : s T = []) (hT' : s T' = []) :
    Runs (natWordFlow u W W' N N' One C T T') s (s[C ↦ enc (w+1) n])
      (n*(9*(w+1)+10) + n + 7*w + 16) := by
  have h' := h
  simp only [Wiring.list] at h'
  nodup_ne h'
  have ha : (One :: C :: T :: T' :: u.list).Nodup := by simp only [Wiring.list]; nodup_intro
  have hz : enc (w+1) 0 = List.replicate (w+1) false := enc_zero (w+1)
  have c1 := zeroWord_runs (W := W) (W' := W') (A := C) (by nodup_intro) (w+1) (s := s) hW hW'
  have c2 := oneWord_runs (W := W) (W' := W') (A := One) (by nodup_intro) w
    (s := s[C ↦ List.replicate (w+1) false ++ s C]) (by simp [*]) (by simp [*]) (by simp [*])
  let S : ℕ → Store K := fun j => s[C ↦ enc (w+1) j][One ↦ enc (w+1) 1]
  have body : ∀ j < n, Runs (incrFlow u One C T T') (S j) (S (j+1)) (9*(w+1)+9) := by
    intro j _
    have hS : u.Clear (S j) := fun A hA => by
      have : A ≠ C ∧ A ≠ One := by
        constructor <;> rintro rfl <;> simp_all [Wiring.list]
      simp [S,this.1,this.2,hu A hA]
    refine (incrFlow_runs u ha (w+1) j (s := S j) (by simp [*, S]) (by simp [*, S]) hS
      (by simp [*, S]) (by simp [*, S])).congr ?_ rfl
    have e : (j : ℤ) + 1 = ((j+1 : ℕ) : ℤ) := by push_cast; rfl
    rw [e]
    clear e
    funext k
    simp only [S]
    chain_at k [C,One]
  have hZ : ∀ Z, Z = N ∨ Z = N' → Z ∉ One :: C :: T :: T' :: u.list := by
    rintro Z (rfl|rfl) <;> simp [*, Wiring.list]
  have r := times_runs (I := N) (I' := N') (by assumption) (incrFlow_avoids u (hZ N (.inl rfl)))
    (incrFlow_avoids u (hZ N' (.inr rfl))) n S (fun _ => 9*(w+1)+9) body
  have e0 : (S 0)[N ↦ unary n][N' ↦ []] =
      (s[C ↦ List.replicate (w+1) false ++ s C])[One ↦ enc (w+1) 1] := by
    funext k
    simp only [S,Nat.cast_zero]
    chain_at k [C,One,N,N']
  rw [e0] at r
  have c4 := dropAll_eq (A := One) (enc (w+1) 1) (s := (S n)[N ↦ unary n][N' ↦ []]) (by simp [*, S])
  refine (c1.seq (c2.seq (r.seq c4))).congr ?_ ?_
  · funext k
    simp only [S]
    chain_at k [C,One,N,N']
  · simp only [Finset.sum_const,Finset.card_range,smul_eq_mul,enc_length]
    ring

/-! ### Factorials -/

/-- Multiply the word on `P` by `n!` for the unary `n` on `N`, counting up on the
word `C` from zero. -/
def factFlow (u : Wiring K) (N N' One C P T T' : K) : Flow K :=
  times N N' (.seq (incrFlow u One C T T') (mulByFlow u C P T T'))

theorem factFlow_runs (u : Wiring K) {N N' One C P T T' : K}
    (h : (N :: N' :: One :: C :: P :: T :: T' :: u.list).Nodup) (w n : ℕ) (p : ℤ)
    {s : Store K} (hN : s N = unary n) (hN' : s N' = []) (hOne : s One = enc w 1)
    (hC : s C = enc w 0) (hP : s P = enc w p) (hu : u.Clear s) (hT : s T = []) (hT' : s T' = []) :
    Runs (factFlow u N N' One C P T T') s (s[C ↦ enc w n][P ↦ enc w (p * n.factorial)])
      (n*(16*w+17+mulCost w)+n+2) := by
  have hu' : u.list.Nodup := (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp
    (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp
    (List.nodup_cons.mp h).2).2).2).2).2).2).2
  have h' := h
  simp only [Wiring.list] at h'
  nodup_ne h'
  have ha : (One :: C :: T :: T' :: u.list).Nodup := by simp only [Wiring.list]; nodup_intro
  have hb : (C :: P :: T :: T' :: u.list).Nodup := by simp only [Wiring.list]; nodup_intro
  have hZ : ∀ Z, Z = N ∨ Z = N' → Z ∉ One :: C :: T :: T' :: u.list ∧
      Z ∉ C :: P :: T :: T' :: u.list := by
    rintro Z (rfl|rfl) <;> simp [*, Wiring.list]
  let S : ℕ → Store K := fun j => s[C ↦ enc w j][P ↦ enc w (p * j.factorial)]
  have body : ∀ j < n, Runs (.seq (incrFlow u One C T T') (mulByFlow u C P T T')) (S j) (S (j+1))
      (16*w+16+mulCost w) := by
    intro j _
    have hS : u.Clear (S j) := fun A hA => by
      have : A ≠ C ∧ A ≠ P := by
        constructor <;> rintro rfl <;> simp_all [Wiring.list]
      simp [S,this.1,this.2,hu A hA]
    have c1 := incrFlow_runs u ha w j (s := S j) (by simp [*, S]) (by simp [*, S]) hS
      (by simp [*, S]) (by simp [*, S])
    have hS' : u.Clear ((S j)[C ↦ enc w (j+1)]) := fun A hA => by
      have : A ≠ C := by rintro rfl; simp_all [Wiring.list]
      simp [this,hS A hA]
    have c2 := mulByFlow_runs u hb w (p * j.factorial) (j+1) (s := (S j)[C ↦ enc w (j+1)])
      (by simp) (by simp [*, S]) hS' (by simp [*, S]) (by simp [*, S])
    refine (c1.seq c2).congr ?_ (by ring)
    have e : p * (j.factorial : ℤ) * ((j : ℤ)+1) = p * ((j+1).factorial : ℕ) := by
      push_cast [Nat.factorial_succ]
      ring
    funext k
    simp only [S,e,Function.update_apply]
    split_ifs <;> simp_all
  have av : ∀ Z, Z = N ∨ Z = N' →
      (Flow.seq (incrFlow u One C T T') (mulByFlow u C P T T')).Avoids Z := fun Z hz =>
    ⟨incrFlow_avoids u (hZ Z hz).1,mulByFlow_avoids u (hZ Z hz).2⟩
  have r := times_runs (I := N) (I' := N') (by assumption) (av N (.inl rfl)) (av N' (.inr rfl))
    n S (fun _ => 16*w+16+mulCost w) body
  have e0 : (S 0)[N ↦ unary n][N' ↦ []] = s := by
    funext k
    simp only [S,Nat.factorial_zero,Nat.cast_one,mul_one,Nat.cast_zero]
    chain_at k [C,P,N,N']
  have e1 : (S n)[N ↦ unary n][N' ↦ []] = s[C ↦ enc w n][P ↦ enc w (p * n.factorial)] := by
    funext k
    simp only [S]
    chain_at k [C,P,N,N']
  rw [e0,e1] at r
  refine r.congr rfl ?_
  simp only [Finset.sum_const,Finset.card_range,smul_eq_mul]
  ring

/-- Multiply the word on `P` by `a!` for the leading run `a` of the list on `X`,
which is popped. The counter word `C` is zero again at the end. -/
def runFactFlow (u : Wiring K) (W W' X N N' One C P T T' : K) : Flow K :=
  .seq (moveRun X N) (.seq (factFlow u N N' One C P T T')
    (.seq (dropAll N) (.seq (dropAll C) (zeroWord W W' C))))

/-- The transitions of one pass of `runFactFlow` on the run `a`, at width `w`. -/
def runFactCost (w a : ℕ) : ℕ := a*(16*w+17+mulCost w) + 3*a + 4*w + 7

/-- The stacks of the factorial flows, which must be distinct. -/
def factStacks (u : Wiring K) (A X W W' N N' One C P T T' : K) : List K :=
  A :: X :: W :: W' :: N :: N' :: One :: C :: P :: T :: T' :: u.list

/-- The product of the factorials of a list. -/
def factProd (l : List ℕ) : ℤ := (l.map fun a => (a.factorial : ℤ)).prod

theorem runFact_loop (u : Wiring K) {A X W W' N N' One C P T T' : K}
    (h : (factStacks u A X W W' N N' One C P T T').Nodup) (w : ℕ) (l : List ℕ) (p : ℤ)
    {s : Store K} (hX : s X = ulist l) (hW : s W = unary w) (hW' : s W' = []) (hN : s N = [])
    (hN' : s N' = []) (hOne : s One = enc w 1) (hC : s C = enc w 0) (hP : s P = enc w p)
    (hu : u.Clear s) (hT : s T = []) (hT' : s T' = []) :
    Runs (.loop (peekCode X) (runFactFlow u W W' X N N' One C P T T')) s
      (s[X ↦ []][P ↦ enc w (p * factProd l)])
      ((l.map fun a => runFactCost w a + 1).sum + 1) := by
  have h' := h
  simp only [factStacks,Wiring.list] at h'
  nodup_ne h'
  induction l generalizing s p with
  | nil =>
    refine (Runs.exit (t := s) (by simp [peekCode,execute,hX])).congr ?_ (by simp)
    have e : p * factProd [] = p := by simp [factProd]
    rw [e]
    funext k
    chain_at k [X,P]
  | cons a l ih =>
    have e : execute (peekCode X) s = (some true,s) := by
      cases a with
      | zero => simp [peekCode,execute,hX]
      | succ a => simp [peekCode,execute,hX,unary_succ]
    have hz : enc w 0 = List.replicate w false := enc_zero w
    have c1 := moveRun_runs (A := X) (B := N) (by assumption) (s := s) (a := a) (r := ulist l)
      (by simpa using hX)
    let s1 := s[X ↦ ulist l][N ↦ unary a ++ s N]
    have hu1 : u.Clear s1 := fun A hA => by
      have : A ≠ X ∧ A ≠ N := by constructor <;> rintro rfl <;> simp_all [Wiring.list]
      simp [s1,this.1,this.2,hu A hA]
    have c2 := factFlow_runs u (N := N) (N' := N') (One := One) (C := C) (P := P) (T := T)
      (T' := T') (by simp only [Wiring.list]; nodup_intro) w a p (s := s1) (by simp [*, s1])
      (by simp [*, s1]) (by simp [*, s1]) (by simp [*, s1]) (by simp [*, s1]) hu1
      (by simp [*, s1]) (by simp [*, s1])
    let s2 := s1[C ↦ enc w a][P ↦ enc w (p * a.factorial)]
    have c3 := dropAll_eq (A := N) (unary a) (s := s2) (by simp [*, s1, s2])
    have c4 := dropAll_eq (A := C) (enc w a) (s := s2[N ↦ []]) (by simp [*, s2])
    have c5 := zeroWord_runs (W := W) (W' := W') (A := C) (by nodup_intro) w
      (s := s2[N ↦ []][C ↦ []]) (by simp [*, s1, s2]) (by simp [*, s1, s2])
    let s' := s[X ↦ ulist l][P ↦ enc w (p * a.factorial)]
    have e5 : s2[N ↦ []][C ↦ []][C ↦ List.replicate w false ++ (s2[N ↦ []][C ↦ []]) C] = s' := by
      funext k
      simp only [s1,s2,s']
      chain_at k [X,N,C,P]
    rw [e5] at c5
    have hu' : u.Clear s' := fun A hA => by
      have : A ≠ X ∧ A ≠ P := by constructor <;> rintro rfl <;> simp_all [Wiring.list]
      simp [s',this.1,this.2,hu A hA]
    have g := ih (p := p * a.factorial) (s := s') (by simp [*, s']) (by simp [*, s'])
      (by simp [*, s']) (by simp [*, s']) (by simp [*, s']) (by simp [*, s']) (by simp [*, s'])
      (by simp [s']) hu' (by simp [*, s']) (by simp [*, s'])
    have e6 : s'[X ↦ []][P ↦ enc w (p * a.factorial * factProd l)] =
        s[X ↦ []][P ↦ enc w (p * factProd (a :: l))] := by
      have : p * a.factorial * factProd l = p * factProd (a :: l) := by
        simp [factProd,mul_assoc]
      rw [this]
      funext k
      simp only [s']
      chain_at k [X,P]
    rw [e6] at g
    refine (Runs.again e (c1.seq (c2.seq (c3.seq (c4.seq c5)))) g).congr rfl ?_
    simp only [runFactCost,length_unary,enc_length,List.map_cons,List.sum_cons]
    omega

/-- Multiply the word on `P` by the product of the factorials of the list on `A`,
which is restored. The width is the unary `w+1` on `W`. -/
def factorialsFlow (u : Wiring K) (A X W W' N N' One C P T T' : K) : Flow K :=
  .seq (copyWord A X T T') (.seq (oneWord W W' One) (.seq (zeroWord W W' C)
    (.seq (.loop (peekCode X) (runFactFlow u W W' X N N' One C P T T'))
      (.seq (dropAll One) (dropAll C)))))

/-- The transitions of `factorialsFlow` on the list `l` at width `w+1`. -/
def factorialsCost (w : ℕ) (l : List ℕ) : ℕ :=
  3*(l.sum+l.length) + 8*w + 20 + (l.map fun a => runFactCost (w+1) a + 1).sum

theorem factorialsFlow_runs (u : Wiring K) {A X W W' N N' One C P T T' : K}
    (h : (factStacks u A X W W' N N' One C P T T').Nodup) (w : ℕ) (l : List ℕ) (p : ℤ)
    {s : Store K} (hA : s A = ulist l) (hX : s X = []) (hW : s W = unary (w+1)) (hW' : s W' = [])
    (hN : s N = []) (hN' : s N' = []) (hOne : s One = []) (hC : s C = []) (hP : s P = enc (w+1) p)
    (hu : u.Clear s) (hT : s T = []) (hT' : s T' = []) :
    Runs (factorialsFlow u A X W W' N N' One C P T T') s (s[P ↦ enc (w+1) (p * factProd l)])
      (factorialsCost w l) := by
  have h' := h
  simp only [factStacks,Wiring.list] at h'
  nodup_ne h'
  have hz : enc (w+1) 0 = List.replicate (w+1) false := enc_zero (w+1)
  have c1 := copyWord_runs (A := A) (B := X) (T := T) (T' := T') (by nodup_intro) (s := s) hT hT'
  let s1 := s[X ↦ ulist l]
  have e1 : s[X ↦ s A ++ s X] = s1 := by simp [s1,hA,hX]
  rw [e1] at c1
  have c2 := oneWord_runs (W := W) (W' := W') (A := One) (by nodup_intro) w (s := s1)
    (by simp [*, s1]) (by simp [*, s1]) (by simp [*, s1])
  have c3 := zeroWord_runs (W := W) (W' := W') (A := C) (by nodup_intro) (w+1)
    (s := s1[One ↦ enc (w+1) 1]) (by simp [*, s1]) (by simp [*, s1])
  let s3 := s1[One ↦ enc (w+1) 1][C ↦ enc (w+1) 0]
  have e3 : s1[One ↦ enc (w+1) 1][C ↦ List.replicate (w+1) false ++ (s1[One ↦ enc (w+1) 1]) C] =
      s3 := by
    simp [*, s1, s3]
  rw [e3] at c3
  have hu3 : u.Clear s3 := fun B hB => by
    have : B ≠ X ∧ B ≠ One ∧ B ≠ C := by
      refine ⟨?_,?_,?_⟩ <;> rintro rfl <;> simp_all [Wiring.list]
    simp [s1,s3,this.1,this.2.1,this.2.2,hu B hB]
  have c4 := runFact_loop u (A := A) h (w+1) l p (s := s3) (by simp [*, s1, s3])
    (by simp [*, s1, s3]) (by simp [*, s1, s3]) (by simp [*, s1, s3]) (by simp [*, s1, s3])
    (by simp [*, s1, s3]) (by simp [*, s1, s3]) (by simp [*, s1, s3]) hu3 (by simp [*, s1, s3])
    (by simp [*, s1, s3])
  have c5 := dropAll_eq (A := One) (enc (w+1) 1)
    (s := s3[X ↦ []][P ↦ enc (w+1) (p * factProd l)]) (by simp [*, s1, s3])
  have c6 := dropAll_eq (A := C) (enc (w+1) 0)
    (s := s3[X ↦ []][P ↦ enc (w+1) (p * factProd l)][One ↦ []]) (by simp [*, s1, s3])
  refine (c1.seq (c2.seq (c3.seq (c4.seq (c5.seq c6))))).congr ?_ ?_
  · funext k
    simp only [s1,s3]
    chain_at k [X,One,C,P]
  · simp only [factorialsCost,enc_length,length_ulist,hA]
    omega

theorem factorialsCost_le (w : ℕ) (l : List ℕ) :
    factorialsCost w l ≤ (l.sum + l.length + 1) * (16*(w+1) + 23 + mulCost (w+1)) := by
  have g : ∀ l : List ℕ, (l.map fun a => runFactCost (w+1) a + 1).sum ≤
      (l.sum + l.length) * (16*(w+1) + 20 + mulCost (w+1)) := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      have ha : runFactCost (w+1) a + 1 ≤ (a+1) * (16*(w+1) + 20 + mulCost (w+1)) := by
        simp only [runFactCost]
        nlinarith
      simp only [List.map_cons,List.sum_cons,List.length_cons]
      nlinarith
  have := g l
  simp only [factorialsCost]
  nlinarith

end Arith

end HasseCounting.Stack
