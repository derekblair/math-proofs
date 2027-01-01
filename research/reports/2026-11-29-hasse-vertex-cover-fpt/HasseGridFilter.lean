import HasseMinorRounds

/-! The grid filter on stacks. The matrix `D + tB` at a grid point `t` lies on
the table stack of the minor sweep. The table starts as the table of `D`. Each
round adds the table of `B` record by record, so round `j` holds the table at
the grid point `j+1`. The round then runs the minor sweep and pushes one bit,
which is set exactly when the sweep counts no failure. Under the entry bounds of
`HasseMinorRounds`, the bit of round `j` is set exactly when `j+1` lies in the
executable grid `Exec.grid`. -/
namespace HasseCounting.Stack.Grid
open Odometer Arith Routines Records

variable {K : Type} [DecidableEq K]

local notation:max s "[" k " ↦ " v "]" => Function.update s k v

/-! ### Records on concatenated tables -/

/-- Move one bit from `A` to `B`. -/
def bitCode (A B : K) : Code K Unit := .take A fun
  | some b => .put B b (.jump ())
  | none => .jump ()

/-- Move the top `w` bits of `A` onto `B` in the same order, for `w` in unary on `I`,
through the empty `T`. -/
def popWord (I I' A B T : K) : Flow K := .seq (times I I' (.step (bitCode A T))) (moveAll T B)

theorem popWord_runs {I I' A B T : K} (h : [I,I',A,B,T].Nodup) (x rest : List Bool)
    {s : Store K} (hA : s A = x ++ rest) (hI : s I = unary x.length) (hI' : s I' = [])
    (hT : s T = []) :
    Runs (popWord I I' A B T) s (s[A ↦ rest][B ↦ x ++ s B]) (4*x.length+3) := by
  have h' := h
  nodup_ne h'
  let S : ℕ → Store K := fun j => s[A ↦ x.drop j ++ rest][T ↦ (x.take j).reverse]
  have body : ∀ j < x.length, Runs (.step (bitCode A T)) (S j) (S (j+1)) 1 := by
    intro j hj
    refine .step ?_
    have e1 : x.drop j ++ rest = x[j] :: (x.drop (j+1) ++ rest) := by
      rw [List.drop_eq_getElem_cons hj]
      rfl
    have e2 : (x.take (j+1)).reverse = x[j] :: (x.take j).reverse := by
      rw [List.take_succ_eq_append_getElem hj,List.reverse_append]
      rfl
    have hSA : S j A = x[j] :: (x.drop (j+1) ++ rest) := by
      simp only [S,Function.update_of_ne (Ne.symm ‹T ≠ A›),Function.update_self,e1]
    simp only [bitCode,execute,hSA,List.head?_cons,List.tail_cons]
    congr 1
    funext k
    simp only [S,e2]
    chain_at k [A,T]
  have av1 : (Flow.step (bitCode A T)).Avoids I := by
    simp [bitCode,Flow.Avoids,Code.avoids, *]
  have av2 : (Flow.step (bitCode A T)).Avoids I' := by
    simp [bitCode,Flow.Avoids,Code.avoids, *]
  have c1 := times_runs ‹I ≠ I'› av1 av2 x.length S (fun _ => 1) body
  have e0 : (S 0)[I ↦ unary x.length][I' ↦ []] = s := by
    funext k
    simp only [S,List.drop_zero,List.take_zero,List.reverse_nil]
    chain_at k [A,T,I,I']
  rw [e0] at c1
  have c2 := moveAll_eq (s := (S x.length)[I ↦ unary x.length][I' ↦ []]) ‹T ≠ B› x.reverse
    (by simp [S, *])
  refine (c1.seq c2).congr ?_ ?_
  · funext k
    simp only [S,List.drop_length,List.take_length,List.reverse_reverse,List.nil_append]
    chain_at k [A,B,T,I,I']
  · simp
    omega

theorem popWord_avoids {I I' A B T Z : K} (hI : I ≠ Z) (hI' : I' ≠ Z) (hA : A ≠ Z) (hB : B ≠ Z)
    (hT : T ≠ Z) : (popWord I I' A B T).Avoids Z := by
  simp [popWord,times,timesCode,bitCode,moveAll,allCode,Flow.Avoids,Code.avoids, *]

/-! ### Adding tables record by record -/

section Add
variable (I I' P Bt Out Bt' X T T' : K) (u : Wiring K)

/-- Pop a record of `P` and a record of `Bt`, push their sum on `Out` and move the
record of `Bt` to `Bt'`. -/
def addStep : Flow K :=
  .seq (popWord I I' P u.lhs T) (.seq (popWord I I' Bt X T) (.seq (copyWord X u.rhs T T')
    (.seq (addFlow u) (.seq (moveWord u.out Out T) (moveWord X Bt' T)))))

/-- Move a record of `Out` back to `P` and one of `Bt'` back to `Bt`. -/
def backStep : Flow K := .seq (popWord I I' Out P T) (popWord I I' Bt' Bt T)

/-- Add the table on `Bt` to the table on `P` record by record, restoring `Bt`. -/
def addTable : Flow K :=
  .seq (.loop (peekCode P) (addStep I I' P Bt Out Bt' X T T' u))
    (.loop (peekCode Out) (backStep I I' P Bt Out Bt' T))

end Add

variable {I I' P Bt Out Bt' X T T' : K} {u : Wiring K}

theorem addStep_runs (h : (I :: I' :: P :: Bt :: Out :: Bt' :: X :: T :: T' :: u.list).Nodup)
    (w : ℕ) (x y : ℤ) (rp rb : List Bool) {s : Store K} (hP : s P = enc w x ++ rp)
    (hB : s Bt = enc w y ++ rb) (hI : s I = unary w) (hI' : s I' = []) (hX : s X = [])
    (hT : s T = []) (hT' : s T' = []) (hu : u.Clear s) :
    Runs (addStep I I' P Bt Out Bt' X T T' u) s
      (s[P ↦ rp][Bt ↦ rb][Out ↦ enc w (x+y) ++ s Out][Bt' ↦ enc w y ++ s Bt']) (17*w+15) := by
  have hl : s u.lhs = [] := hu _ (by simp [Wiring.list])
  have hr : s u.rhs = [] := hu _ (by simp [Wiring.list])
  have ho : s u.out = [] := hu _ (by simp [Wiring.list])
  have hsv : s u.saved = [] := hu _ (by simp [Wiring.list])
  have hu' : u.list.Nodup := h.of_cons.of_cons.of_cons.of_cons.of_cons.of_cons.of_cons.of_cons.of_cons
  have h' := h
  simp only [Wiring.list] at h'
  nodup_ne h'
  have l1 := enc_length w x
  have l2 := enc_length w y
  have c1 := popWord_runs (I := I) (I' := I') (A := P) (B := u.lhs) (T := T) (by nodup_intro)
    (enc w x) rp hP (by rw [l1]; exact hI) hI' hT
  let s1 := s[P ↦ rp][u.lhs ↦ enc w x ++ s u.lhs]
  have c2 := popWord_runs (I := I) (I' := I') (A := Bt) (B := X) (T := T) (s := s1)
    (by nodup_intro) (enc w y) rb (by simp [s1, *]) (by simp [s1, *]) (by simp [s1, *])
    (by simp [s1, *])
  let s2 := s1[Bt ↦ rb][X ↦ enc w y ++ s1 X]
  have c3 := copyWord_runs (A := X) (B := u.rhs) (T := T) (T' := T') (s := s2) (by nodup_intro)
    (by simp [s2,s1, *]) (by simp [s2,s1, *])
  let s3 := s2[u.rhs ↦ s2 X ++ s2 u.rhs]
  have c4 := addFlow_runs u hu' w x y (s := s3) (by simp [s3,s2,s1, *]) (by simp [s3,s2,s1, *])
    (by simp [s3,s2,s1, *]) (by simp [s3,s2,s1, *])
  let s4 := s3[u.lhs ↦ []][u.rhs ↦ []][u.out ↦ enc w (x+y)]
  have c5 := moveWord_runs (A := u.out) (B := Out) (T := T) (s := s4) (by nodup_intro)
    (enc w (x+y)) (by simp [s4]) (by simp [s4,s3,s2,s1, *])
  let s5 := s4[u.out ↦ []][Out ↦ enc w (x+y) ++ s4 Out]
  have c6 := moveWord_runs (A := X) (B := Bt') (T := T) (s := s5) (by nodup_intro) (enc w y)
    (by simp [s5,s4,s3,s2,s1, *]) (by simp [s5,s4,s3,s2,s1, *])
  refine (c1.seq (c2.seq (c3.seq (c4.seq (c5.seq c6))))).congr ?_ ?_
  · funext k
    simp only [s5,s4,s3,s2,s1]
    chain_at k [P,Bt,Out,Bt',X,u.lhs,u.rhs,u.out]
  · simp [s2, s1, enc_length, *]
    omega

theorem backStep_runs (h : [I,I',P,Bt,Out,Bt',T].Nodup) (rec q ro rq : List Bool)
    {s : Store K} (hl : rec.length = q.length) (hO : s Out = rec ++ ro) (hB : s Bt' = q ++ rq)
    (hI : s I = unary rec.length) (hI' : s I' = []) (hT : s T = []) :
    Runs (backStep I I' P Bt Out Bt' T) s
      (s[Out ↦ ro][P ↦ rec ++ s P][Bt' ↦ rq][Bt ↦ q ++ s Bt]) (8*rec.length+6) := by
  have h' := h
  nodup_ne h'
  have c1 := popWord_runs (I := I) (I' := I') (A := Out) (B := P) (T := T) (by nodup_intro)
    rec ro hO hI hI' hT
  have c2 := popWord_runs (I := I) (I' := I') (A := Bt') (B := Bt) (T := T)
    (s := s[Out ↦ ro][P ↦ rec ++ s P]) (by nodup_intro) q rq (by simp [*])
    (by simp [*]) (by simp [*]) (by simp [*])
  refine (c1.seq c2).congr ?_ (by rw [hl]; omega)
  funext k
  chain_at k [Out,P,Bt',Bt]

theorem enc_ne_nil {w : ℕ} (hw : 0 < w) (x : ℤ) : enc w x ≠ [] := by
  rw [← List.length_pos_iff,enc_length]
  exact hw

theorem peek_go {A : K} {s : Store K} {x rest : List Bool} (hx : x ≠ []) (hA : s A = x ++ rest) :
    execute (peekCode A) s = (some true,s) := by
  obtain ⟨b,l,rfl⟩ := List.exists_cons_of_ne_nil hx
  have e : s[A ↦ b :: (l ++ rest)] = s := by
    rw [← List.cons_append,← hA]
    exact Function.update_eq_self A s
  simp [peekCode,execute,hA,e]

theorem peek_stop {A : K} {s : Store K} (hA : s A = []) :
    execute (peekCode A) s = (some false,s) := by
  have e : s[A ↦ []] = s := by
    rw [← hA]
    exact Function.update_eq_self A s
  simp [peekCode,execute,hA,e]

theorem pass1_runs (h : (I :: I' :: P :: Bt :: Out :: Bt' :: X :: T :: T' :: u.list).Nodup)
    {w : ℕ} (hw : 0 < w) :
    ∀ (xs ys : List ℤ) (s : Store K), xs.length = ys.length →
      s P = (xs.map (enc w)).flatten → s Bt = (ys.map (enc w)).flatten →
      s I = unary w → s I' = [] → s X = [] → s T = [] → s T' = [] → u.Clear s →
      Runs (.loop (peekCode P) (addStep I I' P Bt Out Bt' X T T' u)) s
        (s[P ↦ []][Bt ↦ []]
          [Out ↦ ((List.zipWith (·+·) xs ys).map (enc w)).reverse.flatten ++ s Out]
          [Bt' ↦ (ys.map (enc w)).reverse.flatten ++ s Bt'])
        (xs.length*(17*w+16)+1)
  | [], ys, s, hl, hP, hB, _, _, _, _, _, _ => by
    have hy : ys = [] := List.eq_nil_of_length_eq_zero hl.symm
    subst hy
    have h' := h
    nodup_ne h'
    refine (Runs.exit (peek_stop (by simpa using hP))).congr ?_ (by simp)
    funext k
    simp only [List.map_nil,List.flatten_nil] at hP hB
    simp only [List.zipWith_nil_left,List.map_nil,List.reverse_nil,List.flatten_nil,
      List.nil_append]
    chain_at k [P,Bt,Out,Bt']
  | _ :: _, [], _, hl, _, _, _, _, _, _, _, _ => by simp at hl
  | x :: xs, y :: ys, s, hl, hP, hB, hI, hI', hX, hT, hT', hu => by
    have h' := h
    simp only [Wiring.list] at h'
    nodup_ne h'
    have hP' : s P = enc w x ++ (xs.map (enc w)).flatten := by simpa using hP
    have hB' : s Bt = enc w y ++ (ys.map (enc w)).flatten := by simpa using hB
    have c1 := addStep_runs h w x y _ _ hP' hB' hI hI' hX hT hT' hu
    let s1 := s[P ↦ (xs.map (enc w)).flatten][Bt ↦ (ys.map (enc w)).flatten]
      [Out ↦ enc w (x+y) ++ s Out][Bt' ↦ enc w y ++ s Bt']
    have hu1 : u.Clear s1 := by
      intro A hA
      have hA' : A ∈ [u.lhs,u.rhs,u.out,u.factor,u.saved,u.result,u.quo] := hA
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hA'
      rcases hA' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [s1,hu _ hA, *]
    have c2 := pass1_runs h hw xs ys s1 (by simpa using hl) (by simp [s1, *])
      (by simp [s1, *]) (by simp [s1, *]) (by simp [s1, *]) (by simp [s1, *]) (by simp [s1, *])
      (by simp [s1, *]) hu1
    refine (Runs.again (peek_go (enc_ne_nil hw x) hP') c1 c2).congr ?_ ?_
    · funext k
      simp only [s1,List.zipWith_cons_cons,List.map_cons,List.reverse_cons,List.flatten_append,
        List.flatten_cons,List.flatten_nil,List.append_nil,List.append_assoc]
      chain_at k [P,Bt,Out,Bt']
    · simp only [List.length_cons]
      ring

theorem pass2_runs (h : [I,I',P,Bt,Out,Bt',T].Nodup) {w : ℕ} (hw : 0 < w) :
    ∀ (rs qs : List (List Bool)) (s : Store K), rs.length = qs.length →
      (∀ x ∈ rs, x.length = w) → (∀ x ∈ qs, x.length = w) →
      s Out = rs.flatten → s Bt' = qs.flatten → s I = unary w → s I' = [] → s T = [] →
      Runs (.loop (peekCode Out) (backStep I I' P Bt Out Bt' T)) s
        (s[Out ↦ []][Bt' ↦ []][P ↦ rs.reverse.flatten ++ s P][Bt ↦ qs.reverse.flatten ++ s Bt])
        (rs.length*(8*w+7)+1)
  | [], qs, s, hl, _, _, hO, hB, _, _, _ => by
    have hq : qs = [] := List.eq_nil_of_length_eq_zero hl.symm
    subst hq
    have h' := h
    nodup_ne h'
    simp only [List.flatten_nil] at hO hB
    refine (Runs.exit (peek_stop hO)).congr ?_ (by simp)
    funext k
    simp only [List.reverse_nil,List.flatten_nil,List.nil_append]
    chain_at k [Out,Bt',P,Bt]
  | _ :: _, [], _, hl, _, _, _, _, _, _, _ => by simp at hl
  | x :: rs, q :: qs, s, hl, hx, hq, hO, hB, hI, hI', hT => by
    have h' := h
    nodup_ne h'
    have lx := hx x (by simp)
    have lq := hq q (by simp)
    have hO' : s Out = x ++ rs.flatten := by simpa using hO
    have hB' : s Bt' = q ++ qs.flatten := by simpa using hB
    have c1 := backStep_runs h x q rs.flatten qs.flatten (by rw [lx,lq]) hO' hB'
      (by rw [lx]; exact hI) hI' hT
    have c2 := pass2_runs h hw rs qs (s[Out ↦ rs.flatten][P ↦ x ++ s P][Bt' ↦ qs.flatten]
      [Bt ↦ q ++ s Bt]) (by simpa using hl) (fun y hy => hx y (by simp [hy]))
      (fun y hy => hq y (by simp [hy])) (by simp [*]) (by simp [*]) (by simp [*])
      (by simp [*]) (by simp [*])
    have hx0 : x ≠ [] := by
      rw [← List.length_pos_iff,lx]
      exact hw
    refine (Runs.again (peek_go hx0 hO') c1 c2).congr ?_ ?_
    · funext k
      simp only [List.reverse_cons,List.flatten_append,List.flatten_cons,List.flatten_nil,
        List.append_nil,List.append_assoc]
      chain_at k [Out,Bt',P,Bt]
    · simp only [List.length_cons,lx]
      ring

theorem addTable_runs (h : (I :: I' :: P :: Bt :: Out :: Bt' :: X :: T :: T' :: u.list).Nodup)
    {w : ℕ} (hw : 0 < w) (xs ys : List ℤ) (hl : xs.length = ys.length) {s : Store K}
    (hP : s P = (xs.map (enc w)).flatten) (hB : s Bt = (ys.map (enc w)).flatten)
    (hI : s I = unary w) (hI' : s I' = []) (hO : s Out = []) (hB' : s Bt' = []) (hX : s X = [])
    (hT : s T = []) (hT' : s T' = []) (hu : u.Clear s) :
    Runs (addTable I I' P Bt Out Bt' X T T' u) s
      (s[P ↦ ((List.zipWith (·+·) xs ys).map (enc w)).flatten]) (xs.length*(25*w+23)+2) := by
  have h' := h
  simp only [Wiring.list] at h'
  nodup_ne h'
  have c1 := pass1_runs h hw xs ys s hl hP hB hI hI' hX hT hT' hu
  have h2 : [I,I',P,Bt,Out,Bt',T].Nodup := by nodup_intro
  have c2 := pass2_runs h2 hw ((List.zipWith (·+·) xs ys).map (enc w)).reverse
    (ys.map (enc w)).reverse
    (s[P ↦ []][Bt ↦ []][Out ↦ ((List.zipWith (·+·) xs ys).map (enc w)).reverse.flatten ++ s Out]
      [Bt' ↦ (ys.map (enc w)).reverse.flatten ++ s Bt'])
    (by simp [List.length_zipWith,hl])
    (fun x hx => by
      obtain ⟨a,-,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hx)
      exact enc_length _ _)
    (fun x hx => by
      obtain ⟨a,-,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hx)
      exact enc_length _ _)
    (by simp [*]) (by simp [*]) (by simp [*]) (by simp [*]) (by simp [*])
  refine (c1.seq c2).congr ?_ ?_
  · funext k
    simp only [List.reverse_reverse]
    chain_at k [P,Bt,Out,Bt']
  · simp [List.length_zipWith,hl]
    ring

/-! ### Counted loops with the counter in the state -/

/-- `times` with the counter stacks kept in the states of the body, so that the body
need not avoid them. -/
theorem times_loop_exact {I I' : K} (hII : I ≠ I') {p : Flow K} (i : ℕ) (S : ℕ → Store K) (b : ℕ → ℕ)
    (hI : ∀ j ≤ i, S j I = unary (i-j)) (hI' : ∀ j ≤ i, S j I' = unary j)
    (body : ∀ j < i, Runs p ((S j)[I ↦ unary (i-j-1)][I' ↦ unary (j+1)]) (S (j+1)) (b j)) :
    Runs (times I I' p) (S 0) ((S i)[I ↦ unary i][I' ↦ []]) ((∑ j ∈ Finset.range i, (b j + 1)) + i + 2) := by
  have loop := Runs.loop_of (c := timesCode I I') (p := p) i S
    (fun j => (S j)[I ↦ unary (i-j-1)][I' ↦ unary (j+1)]) b (T := (S i)[I ↦ []]) ?_ body ?_
  · have mv := moveAll_eq (s := (S i)[I ↦ []]) hII.symm (unary i)
      (by simp [Function.update_of_ne hII.symm,hI' i le_rfl])
    refine (loop.seq mv).congr ?_ ?_
    · funext k
      by_cases h1 : k = I
      · subst h1
        simp [hII]
      · by_cases h2 : k = I'
        · subst h2
          simp [hII.symm]
        · simp [h1,h2]
    · rw [length_unary]
      omega
  · intro j hj
    have e : unary (i-j) = true :: unary (i-j-1) := by
      rw [show i-j = (i-j-1)+1 by omega]
      rfl
    have e2 : true :: unary j = unary (j+1) := (unary_succ j).symm
    simp only [timesCode,execute,hI j hj.le,e,List.head?_cons,List.tail_cons,
      Function.update_of_ne hII.symm,hI' j hj.le,e2]
  · simp [timesCode,execute,hI i le_rfl]

/-- Recover the uniform budget by summing a constant majorant. -/
theorem times_loop {I I' : K} (hII : I ≠ I') {p : Flow K} (i : ℕ) (S : ℕ → Store K) (b : ℕ)
    (hI : ∀ j ≤ i, S j I = unary (i-j)) (hI' : ∀ j ≤ i, S j I' = unary j)
    (body : ∀ j < i, RunsLE p ((S j)[I ↦ unary (i-j-1)][I' ↦ unary (j+1)]) (S (j+1)) b) :
    RunsLE (times I I' p) (S 0) ((S i)[I ↦ unary i][I' ↦ []]) (i*(b+1)+i+2) := by
  choose ticks le run using body
  let f (j : ℕ) := if h : j < i then ticks j h else 0
  have tr := times_loop_exact hII i S f hI hI' (p := p)
    (fun j hj => by simpa only [f, dite_eq_left hj] using run j hj)
  have bound : (∑ j ∈ Finset.range i, (f j + 1)) ≤ ∑ _j ∈ Finset.range i, (b + 1) := by
    refine Finset.sum_le_sum fun j hj => ?_
    have lt := Finset.mem_range.mp hj
    simp only [f, dite_eq_left lt]
    exact Nat.add_le_add_right (le j lt) 1
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at bound
  exact tr.le (by omega)

/-! ### Tables at grid points -/

/-- The entries of a matrix table, in the order of `pTable`. -/
def vals (M c : ℕ) (P : ℕ → ℕ → ℤ) : List ℤ := (List.range (c*M)).map fun a => P (a % M) (a / M)

theorem pTable_vals (M c W : ℕ) (P : ℕ → ℕ → ℤ) :
    Minor.pTable M c W P = (vals M c P).map (enc (W+1)) := by
  rw [Minor.pTable,vals,List.map_map]
  rfl

theorem zipWith_vals (M c : ℕ) (P Q : ℕ → ℕ → ℤ) :
    List.zipWith (·+·) (vals M c P) (vals M c Q) = vals M c (fun q p => P q p + Q q p) := by
  unfold vals
  generalize List.range (c*M) = l
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

/-- The matrix at the grid point `t`. -/
def pt (Dz Bz : ℕ → ℕ → ℤ) (t : ℕ) (q p : ℕ) : ℤ := Dz q p + t * Bz q p

theorem pt_succ (Dz Bz : ℕ → ℕ → ℤ) (t : ℕ) :
    (fun q p => pt Dz Bz t q p + Bz q p) = pt Dz Bz (t+1) := by
  funext q p
  simp only [pt]
  push_cast
  ring

theorem pt_zero (Dz Bz : ℕ → ℕ → ℤ) : pt Dz Bz 0 = Dz := by
  funext q p
  simp [pt]

theorem length_flatten_of {rs : List (List Bool)} {L : ℕ} (h : ∀ x ∈ rs, x.length = L) :
    rs.flatten.length = rs.length * L := by
  induction rs with
  | nil => simp
  | cons x rs ih =>
    simp only [List.flatten_cons,List.length_append,List.length_cons,h x (by simp),
      ih (fun y hy => h y (by simp [hy]))]
    ring

theorem length_flatten_pTable (M c W : ℕ) (P : ℕ → ℕ → ℤ) :
    (Minor.pTable M c W P).flatten.length = c*M*(W+1) := by
  rw [length_flatten_of (Minor.pTable_width M c W P),Minor.length_pTable]

/-! ### Failure counts are bounded -/

theorem sum_map_le_length {l : List ℕ} {f : ℕ → ℕ} (h : ∀ a ∈ l, f a ≤ 1) :
    (l.map f).sum ≤ l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    have h1 := h a (by simp)
    have h2 := ih (fun b hb => h b (by simp [hb]))
    omega

theorem bad_le (W : ℕ) (x : ℤ) : Minor.bad W x ≤ 1 := by
  unfold Minor.bad
  split_ifs <;> omega

theorem minorsBad_le (W : ℕ) (P : ℕ → ℕ → ℤ) (c M : ℕ) :
    Minor.minorsBad W P c M ≤ 2^(c+M)*(M+1) := by
  have hr : ∀ w, Minor.roundBad W P c M w ≤ M+1 := by
    intro w
    unfold Minor.roundBad
    split_ifs
    · have h1 : Minor.rawBad W P (Minor.picks w c M) (Minor.picks w 0 c) ≤ 1 := by
        unfold Minor.rawBad
        split_ifs
        · omega
        · exact bad_le _ _
      have h2 := sum_map_le_length (l := Minor.skips w c M)
        (f := Minor.augBad W P (Minor.picks w c M) (Minor.picks w 0 c)) (fun _ _ => bad_le _ _)
      have h3 := Minor.length_skips_le w c M
      omega
    · omega
  unfold Minor.minorsBad
  have := Finset.sum_le_card_nsmul (Finset.range (2^(c+M)))
    (fun j => Minor.roundBad W P c M (unrank 2 (c+M) (2^(c+M)-1-j))) (M+1) (fun j _ => hr _)
  simpa using this

/-! ### The grid filter -/

/-- The stacks of the grid filter: those of the minor sweep, the tables of `D` and
`B`, the restore and output stacks of the table addition, a word and two scratch
stacks, the grid counter and its restore stack, and the stack of pass bits. -/
inductive Reg
  | minor (x : Minor.Reg)
  | Dt | Bt | Bt' | Out | X | Wd' | T' | G | G' | Mask
  deriving DecidableEq

variable (g : Reg → K)

/-- Add the table of `B` to the table of the minor sweep, using the arithmetic unit of
the determinant flow and its width. -/
def addB : Flow K :=
  addTable (g (.minor (.det .wid))) (g .Wd') (g (.minor .Ptab)) (g .Bt) (g .Out) (g .Bt') (g .X)
    (g (.minor .T)) (g .T') (Det.alu fun x => g (.minor (.det x)))

/-- Push a set bit on `A` when `Z` is empty, and a clear bit otherwise. -/
def mark (Z A : K) : Flow K := .test (emptyCode Z) (put A true) (put A false)

/-- One grid point: move the table to the next point, run the minor sweep, push the
pass bit and drop the failure count. -/
def gridRound : Flow K :=
  .seq (addB g) (.seq (Minor.minors fun x => g (.minor x))
    (.seq (mark (g (.minor .Bad)) (g .Mask)) (dropAll (g (.minor .Bad)))))

/-- Lay down the table of `D`, run one round per grid point and drop the table. -/
def filter : Flow K :=
  .seq (copyWord (g .Dt) (g (.minor .Ptab)) (g (.minor .T)) (g .T'))
    (.seq (times (g .G) (g .G') (gridRound g)) (dropAll (g (.minor .Ptab))))

/-- The pass bits after `j` rounds, the last round on top. -/
def maskBits (W : ℕ) (Dz Bz : ℕ → ℕ → ℤ) (c M j : ℕ) : List Bool :=
  ((List.range j).map fun l => decide (Minor.minorsBad W (pt Dz Bz (l+1)) c M = 0)).reverse

def gridRoundCost (M c W : ℕ) : ℕ :=
  (c*M*(25*(W+1)+23)+2) + Minor.minorsCost M c W + 2 + (2^(c+M)*(M+1)+1)

def filterCost (M c W G : ℕ) : ℕ :=
  (3*(c*M*(W+1))+3) + (G*(gridRoundCost M c W+1)+G+2) + (c*M*(W+1)+1)

/-- The stacks between rounds. The minor stacks hold the numbers of rows and
columns, the width and the table, and are otherwise empty. The table of `B` lies on
its stack and the scratch stacks are empty. -/
structure Between (M c W : ℕ) (Bz : ℕ → ℕ → ℤ) (tbl : List (List Bool)) (s : Store K) :
    Prop where
  mz : s (g (.minor .Mz)) = unary M
  cn : s (g (.minor .Cn)) = unary c
  wid : s (g (.minor (.det .wid))) = unary (W+1)
  ptab : s (g (.minor .Ptab)) = tbl.flatten
  minor : ∀ x, x ∉ [Minor.Reg.Mz,.Cn,.det .wid,.Ptab] → s (g (.minor x)) = []
  bt : s (g .Bt) = (Minor.pTable M c W Bz).flatten
  scratch : ∀ x ∈ [Reg.Bt',.Out,.X,.Wd',.T'], s (g x) = []

/-- The stacks at the start of the filter: the minor stacks hold only the numbers of
rows and columns and the width, the tables of `D` and `B` and the grid size lie on
their stacks, and the scratch stacks are empty. -/
structure Start (M c W G : ℕ) (Dz Bz : ℕ → ℕ → ℤ) (s : Store K) : Prop where
  mz : s (g (.minor .Mz)) = unary M
  cn : s (g (.minor .Cn)) = unary c
  wid : s (g (.minor (.det .wid))) = unary (W+1)
  minor : ∀ x, x ∉ [Minor.Reg.Mz,.Cn,.det .wid] → s (g (.minor x)) = []
  dt : s (g .Dt) = (Minor.pTable M c W Dz).flatten
  bt : s (g .Bt) = (Minor.pTable M c W Bz).flatten
  gr : s (g .G) = unary G
  scratch : ∀ x ∈ [Reg.Bt',.Out,.X,.Wd',.T',.G'], s (g x) = []

/-- A timed visit to the original minor program. Only its four input
stacks may be nonempty among the minor registers. -/
def MinorVisit (M c W : ℕ) (P : ℕ → ℕ → ℤ) (m : ℕ) : Prop :=
  m ≤ Minor.minorsCost M c W ∧ ∃ s u,
    Runs (Minor.minors fun x => g (.minor x)) s u m ∧
    u (g (.minor .Bad)) = unary (Minor.minorsBad W P c M) ∧
    s (g (.minor .Mz)) = unary M ∧ s (g (.minor .Cn)) = unary c ∧
    s (g (.minor (.det .wid))) = unary (W+1) ∧
    s (g (.minor .Ptab)) = (Minor.pTable M c W P).flatten ∧
    ∀ x, x ∉ [Minor.Reg.Mz,.Cn,.det .wid,.Ptab] → s (g (.minor x)) = []

def gridRoundTicks (M c W m failures : ℕ) :=
  (c*M*(25*(W+1)+23)+2) + m + 2 + (failures+1)

def filterTicks (M c W G : ℕ) (visit : ℕ → ℕ × ℕ) :=
  (3*(c*M*(W+1))+3) +
    ((∑ j ∈ Finset.range G, (let v := visit j; gridRoundTicks M c W v.1 v.2 + 1)) + G + 2) +
    (c*M*(W+1)+1)

theorem gridRoundTicks_le {M c W m failures : ℕ}
    (hm : m ≤ Minor.minorsCost M c W) (hf : failures ≤ 2^(c+M)*(M+1)) :
    gridRoundTicks M c W m failures ≤ gridRoundCost M c W := by
  unfold gridRoundTicks gridRoundCost
  omega

theorem filterTicks_congr {M c W G : ℕ} {a b : ℕ → ℕ × ℕ}
    (eq : ∀ j < G, a j = b j) : filterTicks M c W G a = filterTicks M c W G b := by
  have h : (∑ j ∈ Finset.range G, (gridRoundTicks M c W (a j).1 (a j).2 + 1)) =
      ∑ j ∈ Finset.range G, (gridRoundTicks M c W (b j).1 (b j).2 + 1) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [eq j (Finset.mem_range.mp hj)]
  simp only [filterTicks, h]

theorem filterTicks_le {M c W G : ℕ} {m failures : ℕ → ℕ}
    (hm : ∀ j < G, m j ≤ Minor.minorsCost M c W) (hf : ∀ j < G, failures j ≤ 2^(c+M)*(M+1)) :
    filterTicks M c W G (fun j => (m j, failures j)) ≤ filterCost M c W G := by
  have bound : (∑ j ∈ Finset.range G, (gridRoundTicks M c W (m j) (failures j) + 1)) ≤
      ∑ _j ∈ Finset.range G, (gridRoundCost M c W + 1) := by
    refine Finset.sum_le_sum fun j hj => ?_
    have lt := Finset.mem_range.mp hj
    exact Nat.add_le_add_right (gridRoundTicks_le (hm j lt) (hf j lt)) 1
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at bound
  simp only [filterTicks, filterCost]
  omega

variable {g}

theorem mark_exact {Z A : K} (n : ℕ) {s : Store K} (hZ : s Z = unary n) :
    Runs (mark Z A) s (s[A ↦ decide (n = 0) :: s A]) 2 := by
  cases n with
  | zero =>
    have e : execute (emptyCode Z) s = (some true,s) := by simp [emptyCode,execute,hZ]
    exact Runs.yes (p := put A true) (q := put A false) e (put_runs A true s)
  | succ n =>
    have e : execute (emptyCode Z) s = (some false,s) :=
      Minor.emptyCode_ne (by rw [hZ,unary_succ]; exact List.cons_ne_nil _ _)
    exact Runs.no (p := put A true) (q := put A false) e (put_runs A false s)

theorem mark_runs {Z A : K} (n : ℕ) {s : Store K} (hZ : s Z = unary n) :
    RunsLE (mark Z A) s (s[A ↦ decide (n = 0) :: s A]) 2 :=
  (mark_exact (A := A) n hZ).le le_rfl

theorem gridRound_exact (hg : Function.Injective g) {M c W j : ℕ} {Dz Bz : ℕ → ℕ → ℤ}
    {s : Store K} (hs : Between g M c W Bz (Minor.pTable M c W (pt Dz Bz j)) s) :
    ∃ m, MinorVisit g M c W (pt Dz Bz (j+1)) m ∧
      Runs (gridRound g) s
      (s[g (.minor .Ptab) ↦ (Minor.pTable M c W (pt Dz Bz (j+1))).flatten]
        [g .Mask ↦ decide (Minor.minorsBad W (pt Dz Bz (j+1)) c M = 0) :: s (g .Mask)])
      (gridRoundTicks M c W m (Minor.minorsBad W (pt Dz Bz (j+1)) c M)) := by
  have hm : Function.Injective fun x => g (.minor x) := fun a b e => Reg.minor.inj (hg e)
  have ne : ∀ {a b : Reg}, a ≠ b → g a ≠ g b := fun h e => h (hg e)
  have mz := hs.mz
  have cn := hs.cn
  have wid := hs.wid
  have bt := hs.bt
  have sc := hs.scratch
  simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq] at sc
  obtain ⟨hB',hO,hX,hW',hT'⟩ := sc
  have em : ∀ x, x ∉ [Minor.Reg.Mz,.Cn,.det .wid,.Ptab] → s (g (.minor x)) = [] := hs.minor
  have hT : s (g (.minor .T)) = [] := em _ (by decide)
  have hBad : s (g (.minor .Bad)) = [] := em _ (by decide)
  -- the table addition
  have hn : (g (.minor (.det .wid)) :: g .Wd' :: g (.minor .Ptab) :: g .Bt :: g .Out ::
      g .Bt' :: g .X :: g (.minor .T) :: g .T' ::
      (Det.alu fun x => g (.minor (.det x))).list).Nodup := by
    have := (show [Reg.minor (.det .wid),.Wd',.minor .Ptab,.Bt,.Out,.Bt',.X,.minor .T,.T',
      .minor (.det .lhs),.minor (.det .rhs),.minor (.det .out),.minor (.det .factor),
      .minor (.det .saved),.minor (.det .result),.minor (.det .quo)].Nodup by decide).map hg
    simpa [Wiring.list,Det.alu] using this
  have hu : (Det.alu fun x => g (.minor (.det x))).Clear s := by
    intro A hA
    simp only [Wiring.list,Det.alu,List.mem_cons,List.not_mem_nil,or_false] at hA
    rcases hA with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact em _ (by decide)
  have c1 := addTable_runs hn (w := W+1) (by omega) (vals M c (pt Dz Bz j)) (vals M c Bz)
    (by simp [vals]) (by rw [hs.ptab,pTable_vals]) (by rw [bt,pTable_vals]) wid hW' hO hB' hX hT
    hT' hu
  rw [zipWith_vals,pt_succ,← pTable_vals] at c1
  let s1 := s[g (.minor .Ptab) ↦ (Minor.pTable M c W (pt Dz Bz (j+1))).flatten]
  -- the minor sweep
  have fr : Minor.Frame (fun x => g (.minor x)) M c W (Minor.pTable M c W (pt Dz Bz (j+1))) s1 := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · simp [s1,ne,mz]
    · simp [s1,ne,cn]
    · simp [s1,ne,wid]
    · simp [s1]
    · intro x hx
      have hx' : x ≠ .Ptab := fun e => hx (by simp [e])
      have hx'' : x ∉ [Minor.Reg.Mz,.Cn,.det .wid,.Ptab] := fun e => hx (List.mem_append_left _ e)
      simp only [s1]
      rw [Function.update_of_ne (ne (fun e => hx' (Reg.minor.inj e)))]
      exact em x hx''
  have h0 : ∀ x ∈ [Minor.Reg.D,.B,.L,.Ds,.Cb,.Q,.Cols,.Rows,.Free,.Nc,.Nr,.Cols',.Rows',.Free',
      .det .tab,.det .size], s1 (g (.minor x)) = [] := by
    intro x hx
    have hx' : x ≠ .Ptab := by
      intro e
      subst e
      simp at hx
    simp only [s1]
    rw [Function.update_of_ne (ne (fun e => hx' (Reg.minor.inj e)))]
    refine em x ?_
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx ⊢
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl <;> decide
  obtain ⟨m, le, c2⟩ := Minor.minors_runs hm fr h0
  have hb1 : s1 (g (.minor .Bad)) = [] := by
    simp only [s1]
    rw [Function.update_of_ne (ne (by decide))]
    exact hBad
  rw [hb1,List.append_nil] at c2
  have visit : MinorVisit g M c W (pt Dz Bz (j+1)) m := by
    refine ⟨le, s1, _, c2, Function.update_self _ _ _, fr.mz, fr.cn, fr.wid, fr.ptab, ?_⟩
    intro x hx
    have hx' : x ≠ .Ptab := fun e => hx (by simp [e])
    simp only [s1]
    rw [Function.update_of_ne (ne (fun e => hx' (Reg.minor.inj e)))]
    exact em x hx
  refine ⟨m, visit, ?_⟩
  obtain ⟨n,hn⟩ : ∃ n, Minor.minorsBad W (pt Dz Bz (j+1)) c M = n := ⟨_,rfl⟩
  rw [hn] at c2 ⊢
  let s2 := s1[g (.minor .Bad) ↦ unary n]
  have c3 := mark_exact (Z := g (.minor .Bad)) (A := g .Mask) n (s := s2) (by simp [s2])
  let s3 := s2[g .Mask ↦ decide (n = 0) :: s2 (g .Mask)]
  have c4 := dropAll_eq (A := g (.minor .Bad)) (s := s3) (unary n) (by simp [s3,s2,ne])
  refine (c1.seq (c2.seq (c3.seq c4))).congr ?_ ?_
  · funext k
    simp only [s3,s2,s1]
    have a1 : g .Mask ≠ g (.minor .Bad) := ne (by decide)
    have a2 : g .Mask ≠ g (.minor .Ptab) := ne (by decide)
    have a3 : g (.minor .Bad) ≠ g (.minor .Ptab) := ne (by decide)
    chain_at k [g (.minor .Ptab),g (.minor .Bad),g .Mask]
  · simp only [gridRoundTicks,length_unary,vals,List.length_map,List.length_range]
    omega

theorem gridRound_runs (hg : Function.Injective g) {M c W j : ℕ} {Dz Bz : ℕ → ℕ → ℤ}
    {s : Store K} (hs : Between g M c W Bz (Minor.pTable M c W (pt Dz Bz j)) s) :
    RunsLE (gridRound g) s
      (s[g (.minor .Ptab) ↦ (Minor.pTable M c W (pt Dz Bz (j+1))).flatten]
        [g .Mask ↦ decide (Minor.minorsBad W (pt Dz Bz (j+1)) c M = 0) :: s (g .Mask)])
      (gridRoundCost M c W) := by
  obtain ⟨m, visit, run⟩ := gridRound_exact hg hs
  exact run.le (gridRoundTicks_le visit.1 (minorsBad_le W (pt Dz Bz (j+1)) c M))

/-- The grid filter pushes the pass bit of every grid point `1` to `G`, the last on top,
and restores every other stack. -/
theorem filter_exact (hg : Function.Injective g) {M c W G : ℕ} {Dz Bz : ℕ → ℕ → ℤ}
    {s : Store K} (hs : Start g M c W G Dz Bz s) :
    ∃ m : ℕ → ℕ, (∀ j < G, MinorVisit g M c W (pt Dz Bz (j+1)) (m j)) ∧
      Runs (filter g) s (s[g .Mask ↦ maskBits W Dz Bz c M G ++ s (g .Mask)])
      (filterTicks M c W G (fun j => (m j, Minor.minorsBad W (pt Dz Bz (j+1)) c M))) := by
  have ne : ∀ {a b : Reg}, a ≠ b → g a ≠ g b := fun h e => h (hg e)
  have sc := hs.scratch
  simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq] at sc
  obtain ⟨hB',hO,hX,hW',hT',hG'⟩ := sc
  have em := hs.minor
  have hT : s (g (.minor .T)) = [] := em _ (by decide)
  have hP : s (g (.minor .Ptab)) = [] := em _ (by decide)
  have c1 := copyWord_runs (A := g .Dt) (B := g (.minor .Ptab)) (T := g (.minor .T))
    (T' := g .T') (s := s) (by
      have := (show [Reg.Dt,.minor .Ptab,.minor .T,.T'].Nodup by decide).map hg
      simpa only [List.map_cons,List.map_nil] using this) hT hT'
  rw [hs.dt,hP,List.append_nil] at c1
  let s1 := s[g (.minor .Ptab) ↦ (Minor.pTable M c W Dz).flatten]
  let S : ℕ → Store K := fun j => s1[g (.minor .Ptab) ↦ (Minor.pTable M c W (pt Dz Bz j)).flatten]
    [g .Mask ↦ maskBits W Dz Bz c M j ++ s (g .Mask)][g .G ↦ unary (G-j)][g .G' ↦ unary j]
  have hS0 : S 0 = s1 := by
    funext k
    simp only [S,s1,pt_zero,maskBits,List.range_zero,List.map_nil,List.reverse_nil,
      List.nil_append,Nat.sub_zero,unary_zero]
    have a1 : g .Mask ≠ g (.minor .Ptab) := ne (by decide)
    have a2 : g .G ≠ g (.minor .Ptab) := ne (by decide)
    have a3 : g .G' ≠ g (.minor .Ptab) := ne (by decide)
    have a4 : g .G ≠ g .Mask := ne (by decide)
    have a5 : g .G' ≠ g .Mask := ne (by decide)
    have a6 : g .G' ≠ g .G := ne (by decide)
    have e1 := hs.gr
    chain_at k [g (.minor .Ptab),g .Mask,g .G,g .G']
  let bad := fun j => Minor.minorsBad W (pt Dz Bz (j+1)) c M
  have body : ∀ j < G, ∃ m, MinorVisit g M c W (pt Dz Bz (j+1)) m ∧
      Runs (gridRound g)
      ((S j)[g .G ↦ unary (G-j-1)][g .G' ↦ unary (j+1)]) (S (j+1)) (gridRoundTicks M c W m (bad j)) := by
    intro j hj
    let t := (S j)[g .G ↦ unary (G-j-1)][g .G' ↦ unary (j+1)]
    have bw : Between g M c W Bz (Minor.pTable M c W (pt Dz Bz j)) t := by
      refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
      · simp [t,S,s1,ne,hs.mz]
      · simp [t,S,s1,ne,hs.cn]
      · simp [t,S,s1,ne,hs.wid]
      · simp [t,S,s1,ne]
      · intro x hx
        have hx' : x ≠ .Ptab := fun e => hx (by simp [e])
        have hx'' : x ∉ [Minor.Reg.Mz,.Cn,.det .wid] := fun e => hx (by
          simp only [List.mem_cons,List.not_mem_nil,or_false] at e ⊢
          rcases e with rfl | rfl | rfl <;> simp)
        simp only [t,S,s1]
        rw [Function.update_of_ne (ne (by simp)),Function.update_of_ne (ne (by simp)),
          Function.update_of_ne (ne (by simp)),Function.update_of_ne (ne (by simp)),
          Function.update_of_ne (ne (by simp)),
          Function.update_of_ne (ne (fun e => hx' (Reg.minor.inj e))),
          Function.update_of_ne (ne (fun e => hx' (Reg.minor.inj e)))]
        exact em x hx''
      · simp [t,S,s1,ne,hs.bt]
      · intro x hx
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> simp [t,S,s1, *]
    obtain ⟨m, visit, r⟩ := gridRound_exact hg bw
    refine ⟨m, visit, r.congr ?_ rfl⟩
    funext k
    simp only [t,S,s1]
    have e1 : maskBits W Dz Bz c M (j+1) =
        decide (Minor.minorsBad W (pt Dz Bz (j+1)) c M = 0) :: maskBits W Dz Bz c M j := by
      simp [maskBits,List.range_succ]
    have e2 : G-(j+1) = G-j-1 := by omega
    have a1 : g .Mask ≠ g (.minor .Ptab) := ne (by decide)
    have a2 : g .G ≠ g (.minor .Ptab) := ne (by decide)
    have a3 : g .G' ≠ g (.minor .Ptab) := ne (by decide)
    have a4 : g .G ≠ g .Mask := ne (by decide)
    have a5 : g .G' ≠ g .Mask := ne (by decide)
    have a6 : g .G' ≠ g .G := ne (by decide)
    rw [e1,e2]
    chain_at k [g (.minor .Ptab),g .Mask,g .G,g .G']
  choose time visit run using body
  let m := fun j => if hj : j < G then time j hj else 0
  refine ⟨m, fun j hj => by simpa only [m, dite_eq_left hj] using visit j hj, ?_⟩
  have c2 := times_loop_exact (ne (by decide) : g .G ≠ g .G') G S
    (fun j => gridRoundTicks M c W (m j) (bad j)) (p := gridRound g)
    (fun j _ => by simp [S,ne]) (fun j _ => by simp [S])
    (fun j hj => by simpa only [m, dite_eq_left hj] using run j hj)
  rw [hS0] at c2
  let s3 := (S G)[g .G ↦ unary G][g .G' ↦ []]
  have c3 := dropAll_eq (A := g (.minor .Ptab)) (s := s3)
    (Minor.pTable M c W (pt Dz Bz G)).flatten (by simp [s3,S,ne])
  refine (c1.seq (c2.seq c3)).congr ?_ ?_
  · funext k
    simp only [s3,S,s1]
    have a1 : g .Mask ≠ g (.minor .Ptab) := ne (by decide)
    have a2 : g .G ≠ g (.minor .Ptab) := ne (by decide)
    have a3 : g .G' ≠ g (.minor .Ptab) := ne (by decide)
    have a4 : g .G ≠ g .Mask := ne (by decide)
    have a5 : g .G' ≠ g .Mask := ne (by decide)
    have a6 : g .G' ≠ g .G := ne (by decide)
    have e1 := hs.gr
    chain_at k [g (.minor .Ptab),g .Mask,g .G,g .G']
  · simp only [filterTicks,length_flatten_pTable,bad]
    omega

theorem filter_runs (hg : Function.Injective g) {M c W G : ℕ} {Dz Bz : ℕ → ℕ → ℤ}
    {s : Store K} (hs : Start g M c W G Dz Bz s) :
    RunsLE (filter g) s (s[g .Mask ↦ maskBits W Dz Bz c M G ++ s (g .Mask)])
      (filterCost M c W G) := by
  obtain ⟨m, visits, run⟩ := filter_exact hg hs
  exact run.le (filterTicks_le (m := m) (failures := fun j => Minor.minorsBad W (pt Dz Bz (j+1)) c M)
    (fun j hj => (visits j hj).1)
    (fun j _ => minorsBad_le W (pt Dz Bz (j+1)) c M))

/-! ### The bits are the executable grid -/

/-- With entry bounds `ED` and `EB` on the tables of `D` and `B`, and a width that holds
every minor at the last grid point, the grid point `j+1` passes the executable filter
exactly when the round of `j` counts no failure. -/
theorem mem_grid_iff {κ : Type} [Fintype κ] [DecidableEq κ] {M c W n ED EB : ℕ}
    (nk : κ ≃ Fin M) (Dz Bz : ℕ → ℕ → ℤ)
    (D B : κ → CoMoMRecursiveEvaluator.Alphabet (c+1) → ℚ)
    (hD : ∀ k a, D k a = Dz (nk k) (Exec.number (c+1) a))
    (hB : ∀ k a, B k a = Bz (nk k) (Exec.number (c+1) a))
    (hDz : ∀ q < M, ∀ p < c, |Dz q p| ≤ ED) (hBz : ∀ q < M, ∀ p < c, |Bz q p| ≤ EB)
    (hE : 1 ≤ ED + gridSize (c+1) M n * EB)
    (hW : (c+1).factorial * (ED + gridSize (c+1) M n * EB)^(c+1) < 2^W)
    {j : ℕ} (hj : j < gridSize (c+1) M n) :
    ((j : ℚ)+1) ∈ Exec.grid D B n ↔ Minor.minorsBad W (pt Dz Bz (j+1)) c M = 0 := by
  have hcard : Fintype.card κ = M := by rw [Fintype.card_congr nk,Fintype.card_fin]
  have hX : ∀ k a, CoMoMGenericMinors.perturb D B ((j:ℚ)+1) k a =
      (pt Dz Bz (j+1) (nk k) (Exec.number (c+1) a) : ℚ) := by
    intro k a
    simp only [CoMoMGenericMinors.perturb,hD,hB,pt]
    push_cast
    ring
  have hP : ∀ q < M, ∀ p < c, |pt Dz Bz (j+1) q p| ≤ ((ED + gridSize (c+1) M n * EB : ℕ) : ℤ) := by
    intro q hq p hp
    have h1 := hDz q hq p hp
    have h2 := hBz q hq p hp
    have h3 : ((j+1 : ℕ) : ℤ) ≤ (gridSize (c+1) M n : ℤ) := by exact_mod_cast hj
    have h4 : |((j+1 : ℕ) : ℤ) * Bz q p| ≤ (gridSize (c+1) M n : ℤ) * EB := by
      rw [abs_mul,abs_of_nonneg (by positivity)]
      exact mul_le_mul h3 h2 (abs_nonneg _) (by positivity)
    calc |pt Dz Bz (j+1) q p| ≤ |Dz q p| + |((j+1 : ℕ) : ℤ) * Bz q p| := abs_add_le _ _
      _ ≤ ED + gridSize (c+1) M n * EB := add_le_add h1 h4
      _ = ((ED + gridSize (c+1) M n * EB : ℕ) : ℤ) := by push_cast; ring
  rw [Exec.grid,Finset.mem_filter,hcard]
  have hm : ((j:ℚ)+1) ∈ ExactPerturbation.grid (gridSize (c+1) M n) :=
    Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr hj,rfl⟩
  rw [and_iff_right hm]
  exact Minor.pass_iff_minorsBad nk (pt Dz Bz (j+1)) hE c _ hX hP hW

/-- Under the bounds of `mem_grid_iff`, the pass bits that the grid filter pushes are the
membership bits of the executable grid, the last grid point on top. -/
theorem maskBits_eq {κ : Type} [Fintype κ] [DecidableEq κ] {M c W n ED EB : ℕ}
    (nk : κ ≃ Fin M) (Dz Bz : ℕ → ℕ → ℤ)
    (D B : κ → CoMoMRecursiveEvaluator.Alphabet (c+1) → ℚ)
    (hD : ∀ k a, D k a = Dz (nk k) (Exec.number (c+1) a))
    (hB : ∀ k a, B k a = Bz (nk k) (Exec.number (c+1) a))
    (hDz : ∀ q < M, ∀ p < c, |Dz q p| ≤ ED) (hBz : ∀ q < M, ∀ p < c, |Bz q p| ≤ EB)
    (hE : 1 ≤ ED + gridSize (c+1) M n * EB)
    (hW : (c+1).factorial * (ED + gridSize (c+1) M n * EB)^(c+1) < 2^W) :
    maskBits W Dz Bz c M (gridSize (c+1) M n) =
      ((List.range (gridSize (c+1) M n)).map fun j : ℕ =>
        decide (((j : ℚ)+1) ∈ Exec.grid D B n)).reverse := by
  unfold maskBits
  congr 1
  refine List.map_congr_left fun j hj => ?_
  exact decide_eq_decide.mpr (mem_grid_iff nk Dz Bz D B hD hB hDz hBz hE hW
    (List.mem_range.mp hj)).symm

end HasseCounting.Stack.Grid
