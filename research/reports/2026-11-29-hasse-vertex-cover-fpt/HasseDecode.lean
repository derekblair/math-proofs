import HasseExecutableCount

/-! Parse the specified unary header and row-major table. The
external interface has just Boolean lists as input and output. -/
namespace HasseCounting.Exec
open HasseVertexCoverFPT

def header : List Bool → ℕ × List Bool
  | [] => (0,[])
  | false :: l => (0,l)
  | true :: l =>
    let h := header l
    (h.1+1,h.2)

theorem header_eq (n : ℕ) (l : List Bool) :
    header (List.replicate n true ++ false :: l) = (n,l) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,header,ih]

def entry (n : ℕ) (l : List Bool) (i j : Fin n) : Bool :=
  l[(finProdFinEquiv (i,j)).val]?.getD false

theorem matrix_flat (n : ℕ) (D : Fin n → Fin n → Bool) :
    (List.ofFn fun i : Fin n => List.ofFn (D i)).flatten =
      List.ofFn (fun t : Fin (n*n) => Function.uncurry D (finProdFinEquiv.symm t)) := by
  rw [List.ofFn_mul]
  congr 1
  apply congrArg List.ofFn
  funext i
  apply congrArg List.ofFn
  funext j
  have e (h : i.val*n+j.val < n*n) :
      (⟨i.val*n+j.val,h⟩ : Fin (n*n)) = finProdFinEquiv (i,j) := by
    apply Fin.ext
    change _ = j.val + n*i.val
    ac_rfl
  rw [e,Equiv.symm_apply_apply]
  rfl

theorem entry_eq (n : ℕ) (D : Fin n → Fin n → Bool) :
    entry n (List.ofFn fun i : Fin n => List.ofFn (D i)).flatten = D := by
  rw [matrix_flat]
  funext i j
  unfold entry
  rw [List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact (finProdFinEquiv (i,j)).isLt)]
  rw [List.getElem_ofFn,Option.getD_some]
  exact congrArg (Function.uncurry D) (finProdFinEquiv.symm_apply_apply (i,j))

def checked (n : ℕ) (D : Fin n → Fin n → Bool) : Option Input :=
  if h : ∀ i, D i i = false then
    if t : ∀ i j k, D i j = true → D j k = true → D i k = true then
      some ⟨n,D,h,fun {i j k} => t i j k⟩
    else none
  else none

def decode (l : List Bool) : Option Input :=
  let h := header l
  checked h.1 (entry h.1 h.2)

theorem decode_eq (I : Input) : decode (encodeInput I) = some I := by
  have t : ∀ i j k, I.ltTable i j = true → I.ltTable j k = true → I.ltTable i k = true :=
    fun _ _ _ => I.trans
  rw [encodeInput,List.append_assoc,List.singleton_append,decode,header_eq]
  change checked I.n _ = _
  rw [entry_eq,checked,dite_eq_left I.irrefl,dite_eq_left t]

def countBits (l : List Bool) : List Bool := ((decode l).map output).getD []

theorem countBits_exact (I : Input) :
    countBits (encodeInput I) = encodeCount (count I) := by
  simp [countBits,decode_eq,output_eq]

end HasseCounting.Exec
