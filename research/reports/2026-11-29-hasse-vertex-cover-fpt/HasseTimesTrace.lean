import HasseMultiplier

/-! Compositional time theorem for binary multiplication. A width
w iteration uses one dispatch, w+1 column transitions and w+1
return transitions. One final dispatch exits the routine. -/
namespace HasseCounting.Stack.Mul

variable {K L : Type} [DecidableEq K] (s : Store K) (p : Program (Wire K) L)
    (start : L) (feed : Bool → Bool → Bool → L) (rewind exit : L)

theorem columns (code : ∀ e a c, p (feed e a c) = column feed rewind e a c)
    (x y z u v : List Bool) (e a c : Bool) (h : z.length = y.length) :
    Trace p (some (feed e a c)) (mem s x y z u v) (some rewind)
      (mem s x [] [] (y.reverse ++ u) ((digitPass e a c y z).reverse ++ v)) (y.length+1) := by
  induction y generalizing z a c u v with
  | nil =>
    have : z = [] := by simpa using h
    subst z
    refine .step ?_ .refl
    simp [code,column,execute,mem,digitPass]
  | cons b y ih =>
    cases z with
    | nil => simp at h
    | cons d z =>
      simp only [digitPass,List.reverse_cons,List.append_assoc,List.singleton_append]
      refine .step ?_ (ih z (b :: u) (sumBit a (e && b) c :: v)
        d (carry a (e && b) c) (by simpa using h))
      simp [code,column,execute,mem]

theorem backwards (code : p rewind = restore rewind start)
    (x y z u v : List Bool) (h : v.length = u.length) :
    Trace p (some rewind) (mem s x y z u v) (some start)
      (mem s x (u.reverse ++ y) (v.reverse ++ z) [] []) (u.length+1) := by
  induction u generalizing v y z with
  | nil =>
    have : v = [] := by simpa using h
    subst v
    refine .step ?_ .refl
    simp [code,restore,execute,mem]
  | cons b u ih =>
    cases v with
    | nil => simp at h
    | cons d v =>
      simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
      refine .step ?_ (ih (b :: y) (d :: z) v (by simpa using h))
      simp [code,restore,execute,mem]

def ticks (n w : ℕ) := n*(2*w+3)+1

theorem times_trace (enter : p start = next feed exit)
    (step : ∀ e a c, p (feed e a c) = column feed rewind e a c)
    (back : p rewind = restore rewind start)
    (x y z : List Bool) (h : z.length = y.length) :
    Trace p (some start) (mem s x y z [] []) (some exit)
      (mem s [] y (product x y z) [] []) (ticks x.length y.length) := by
  induction x generalizing z with
  | nil =>
    simp only [List.length_nil,ticks,Nat.zero_mul]
    refine .step ?_ .refl
    simp [enter,next,execute,mem,product]
  | cons e x ih =>
    have sz := (digit_step e y z h).1
    have f := columns s p feed rewind step x y z [] [] e false false h
    simp only [List.append_nil] at f
    have g := backwards s p start rewind back x [] [] y.reverse (digit e y z).reverse
      (by simp [sz])
    simp only [List.reverse_reverse,List.append_nil,List.length_reverse] at g
    have a := (f.append g).append (ih _ sz)
    rw [List.length_cons,show ticks (x.length+1) y.length =
      ticks x.length y.length + (y.length+1+(y.length+1)) + 1 by
        unfold ticks; rw [Nat.succ_mul]; omega]
    refine .step ?_ a
    simp [enter,next,execute,mem]

theorem times_exact (enter : p start = next feed exit)
    (step : ∀ e a c, p (feed e a c) = column feed rewind e a c)
    (back : p rewind = restore rewind start)
    (x y : List Bool) (fit : value x.reverse * value y < 2^y.length) :
    ∃ z, Trace p (some start) (mem s x y (List.replicate y.length false) [] [])
      (some exit) (mem s [] y z [] []) (ticks x.length y.length) ∧
      z.length = y.length ∧ value z = value x.reverse * value y :=
  ⟨_,times_trace s p start feed rewind exit enter step back x y _ (by simp),
    (product_spec _ _ _ (by simp)).1,product_exact x y fit⟩

end HasseCounting.Stack.Mul
