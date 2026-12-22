import MathProofs.ATSPCore.CellRanks

/-! In-place relocation by a binary number of records. -/
namespace ATSPCore.Build
open Cells Meter

def slide (d : ℕ) : ℕ → Cmd FamilyRoom
  | 0 => .nop
  | m+1 => .seq (copy (output m) (output (d+m))) (slide d m)

theorem slide_size (d m : ℕ) : (slide d m).size = 2*m+1 := by
  induction m <;> simp [slide,copy,Cmd.size, *]; omega

theorem slide_uses (d m : ℕ) {Q : FamilyRoom → Prop}
    (out : ∀ i < m, i+d < m → Q (output i) ∧ Q (output (d+i))) :
    (slide d (m-d)).Uses Q := by
  suffices ∀ a ≤ m-d, (slide d a).Uses Q from this _ le_rfl
  intro a
  induction a with
  | zero => exact fun _ => trivial
  | succ a ih =>
    intro h
    obtain ⟨x,y⟩ := out a (by omega) (by omega)
    exact ⟨⟨x,x,y⟩,ih (by omega)⟩

theorem slide_run (d m : ℕ) (s : Store FamilyRoom) :
    ∃ t, Runs (slide d m) s t m ∧
      (∀ i < m, t (output (d+i)) = s (output i)) ∧
      ∀ a, (∀ i < m, a ≠ output (d+i)) → t a = s a := by
  induction m generalizing s with
  | zero => exact ⟨s,.nop _,by simp,fun _ _ => rfl⟩
  | succ m ih =>
    obtain ⟨t,r,get,far⟩ := ih (Function.update s (output (d+m)) (s (output m)))
    refine ⟨t,?_,?_,?_⟩
    · unfold slide
      rw [Nat.add_comm m 1]
      exact Runs.seq (Runs.gate (fun x _ => x) _ _ _ _) r
    · intro i hi
      by_cases e : i = m
      · subst i
        rw [far _ (fun j hj => by simp [output,dest,show m ≠ j by omega])]
        simp
      rw [get i (by omega)]
      simp [Function.update,output,dest,show i ≠ d+m by omega]
    · intro a ha
      rw [far _ (fun i hi => ha i (by omega)),Function.update_of_ne (ha m (by omega))]

def barrel (m : ℕ) : ℕ → List FamilyRoom → Cmd FamilyRoom
  | _, [] => .nop
  | d, a::l => .seq (barrel m (2*d) l) (.test a (slide d (m-d)) .nop)

def inputBit (i : ℕ) : FamilyRoom := .inr (.inl i)

theorem barrel_size (m d : ℕ) (l : List FamilyRoom) :
    (barrel m d l).size ≤ 1+l.length*(2*m+4) := by
  induction l generalizing d with
  | nil => simp [barrel,Cmd.size]
  | cons a l ih =>
    simp only [barrel,Cmd.size,slide_size,List.length_cons,Nat.succ_mul l.length]
    have := ih (2*d)
    omega

theorem barrel_uses (m d : ℕ) (l : List FamilyRoom) {Q : FamilyRoom → Prop}
    (ports : ∀ a ∈ l, Q a) (out : ∀ i < m, Q (output i)) :
    (barrel m d l).Uses Q := by
  induction l generalizing d with
  | nil => trivial
  | cons a l ih =>
    exact ⟨ih _ (fun x hx => ports x (by simp [hx])),ports a (by simp),
      slide_uses d m (fun i h g => ⟨out i h,out _ (by omega)⟩),trivial⟩


theorem barrel_run (m d : ℕ) (l : List FamilyRoom)
    (ports : ∀ a ∈ l, ∃ i, a = inputBit i) (s : Store FamilyRoom) :
    ∃ t u, Runs (barrel m d l) s t u ∧ u ≤ l.length*(m+1) ∧
      (∀ i, d*number (l.map s)+i < m →
        t (output (d*number (l.map s)+i)) = s (output i)) ∧
      ∀ i, t (inputBit i) = s (inputBit i) := by
  induction l generalizing d with
  | nil => exact ⟨s,0,.nop _,by simp,by simp [number],fun _ => rfl⟩
  | cons a l ih =>
    obtain ⟨r,u,run,time,get,keep⟩ := ih (2*d) (fun x hx => ports x (by simp [hx]))
    obtain ⟨b,rfl⟩ := ports a (by simp)
    rw [barrel,List.length_cons,Nat.succ_mul l.length,List.map_cons,number,Nat.mul_add d,
      ← Nat.mul_assoc d,Nat.mul_comm d 2]
    cases h : s (inputBit b) with
    | false =>
      refine ⟨r,_,run.seq (.no ((keep b).trans h) (.nop _)),by omega,?_,keep⟩
      simpa using get
    | true =>
      obtain ⟨t,move,read,far⟩ := slide_run d (m-d) r
      refine ⟨t,_,run.seq (.yes ((keep b).trans h) move),by omega,?_,?_⟩
      · simp only [Bool.toNat_true,Nat.mul_one]
        intro i hi
        rw [Nat.add_comm _ d,Nat.add_assoc,read _ (by omega),get _ (by omega)]
      · intro i
        rw [far _ (fun _ _ => by simp [inputBit,output,dest]),keep]

/-- Record count as an affine function of the encoded dimension. -/
def records (base stride j : ℕ) := base + stride*j

/-- Move the payload before writing the rank prefix. No gate or port type parameter. -/
def attach (m k w q base stride : ℕ) : Cmd FamilyRoom :=
  .seq (.seq (barrel m (stride*q) (addrWord w)) (slide (base*q) (m-base*q)))
    (prefixWriter (fun j => records base stride j*q) k w (ranks (records base stride k) q))

variable (m k w q base stride : ℕ)

theorem attach_size : (attach m k w q base stride).size ≤
    1+w*(2*m+4)+(2*m+1)+1+(2*(k+1)+1+w*(4*(k+1)+2)+2*(records base stride k*q)+2)+1 := by
  have h := barrel_size m (stride*q) (addrWord w)
  simp only [addrWord,List.length_map,List.length_range] at h
  have g : (slide (base*q) (m-base*q)).size ≤ 2*m+1 := by rw [slide_size]; omega
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h g) le_rfl)
    (prefixWriter_size ..)) le_rfl

theorem attach_uses {Q : FamilyRoom → Prop}
    (row : ∀ i ≤ k, Q (addrRow i)) (carry : Q (.inl (.inr ())))
    (word : ∀ i < w, Q (inputBit i)) (out : ∀ i < max m (records base stride k*q), Q (output i)) :
    (attach m k w q base stride).Uses Q := by
  have o : ∀ i < m, Q (output i) := fun i hi => out i (by omega)
  refine ⟨⟨barrel_uses _ _ _ ?_ o,slide_uses _ _ (fun i h g => ⟨o _ h,o _ (by omega)⟩)⟩,
    prefixWriter_uses _ k w _ row carry word (fun i hi => out i (by omega))⟩
  intro a ha
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
  exact word i (List.mem_range.mp hi)

def readImage (s : Store FamilyRoom) (n : ℕ) :=
  (List.range n).map (fun i => s (output i))

theorem attach_run (s : Store FamilyRoom) (n g : ℕ)
    (hn : number ((addrWord w).map s) = n) (fit : n ≤ k) (room : records base stride n*q+g ≤ m) :
    ∃ t u, Runs (attach m k w q base stride) s t u ∧
      u ≤ w*(m+1)+m+(k+1+w*(2*(k+1))+records base stride k*q) ∧
      readImage t (records base stride n*q+g) = ranks (records base stride n) q ++ readImage s g ∧
      ∀ i, t (inputBit i) = s (inputBit i) := by
  have ports : ∀ a ∈ addrWord (B := ℕ) (k := 0) w, ∃ i, a = inputBit i := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    exact ⟨i,rfl⟩
  obtain ⟨r,u,move,time,get,keep⟩ := barrel_run m (stride*q) _ ports s
  rw [hn,Nat.mul_right_comm stride q n] at get
  obtain ⟨v,shift,read,far⟩ := slide_run (base*q) (m-base*q) r
  have same (i : ℕ) : v (inputBit i) = s (inputBit i) := by
    rw [far _ (fun _ _ => by simp [output,dest,inputBit]),keep]
  simp only [addrWord,List.length_map,List.length_range] at time
  have eq : (addrWord w).map v = (addrWord w).map s := by
    apply List.map_congr_left
    intro a ha
    obtain ⟨i,rfl⟩ := ports a ha
    exact same i
  obtain ⟨t,z,write,cost,headBits,word,tailBits,_⟩ :=
    prefixWriter_run (fun a => records base stride a*q) k w (ranks (records base stride k) q)
      (fun _ _ h => Nat.mul_le_mul_right q (Nat.add_le_add_left (Nat.mul_le_mul_left stride h) base))
      (ranks_length ..) v n (by rw [eq,hn]) fit
  refine ⟨t,_,(move.seq shift).seq write,Nat.add_le_add (Nat.add_le_add time (Nat.sub_le _ _)) cost,?_,fun i => (word i).trans (same i)⟩
  rw [ranks_take q (show records base stride n ≤ records base stride k from
    Nat.add_le_add_left (Nat.mul_le_mul_left stride fit) base)] at headBits
  rw [readImage,List.range_add,List.map_append,List.map_map,headBits]
  congr 1
  apply List.map_congr_left
  intro i hi
  have := List.mem_range.mp hi
  apply (tailBits (records base stride n*q+i) (by omega)).trans
  rw [records,Nat.add_mul] at room ⊢
  rw [Nat.add_assoc,read _ (by omega),get _ (by omega)]

open Circuit
variable {I O : Type} [DecidableEq I] [Fintype I] [Fintype O] [Emit.Enum I] [Emit.Enum O]

theorem attach_net (s : Store FamilyRoom) (p : ℕ) (c : Net I O)
    (hn : number ((addrWord w).map s) = Fintype.card I) (fit : Fintype.card I ≤ k)
    (room : Fintype.card I*q+(netBits p c).length ≤ m)
    (payload : readImage s (netBits p c).length = netBits p c)
    (bound : Fintype.card I ≤ 2^q) (hc : c.ops.length ≤ p) :
    ∃ t u, Runs (attach m k w q 0 1) s t u ∧
      u ≤ w*(m+1)+m+(k+1+w*(2*(k+1))+k*q) ∧
      ∀ (enc : I → ℕ) (d : Net I O), (∀ i, enc i < 2^q) → d.ops.length ≤ p →
        (readImage t (Fintype.card I*q+(netBits p c).length) = numberedBits p q enc d ↔
          enc = rank ∧ d = c) := by
  have h := attach_run m k w q 0 1 s _ (netBits p c).length hn fit
  simp only [records,one_mul,zero_add] at h
  obtain ⟨t,u,r,cost,img,_⟩ := h room
  rw [payload,← portBits_rank (I := I)] at img
  refine ⟨t,u,r,cost,fun enc d he hd => ?_⟩
  rw [img]
  constructor
  · intro e
    exact numbered_unique p q enc bound he hd hc e.symm
  · rintro ⟨rfl,rfl⟩
    rfl

variable (n p b a : ℕ)

theorem test_records (j : ℕ) :
    records (testCount n p b a 0) (n+a) j = testCount n p b a j := by
  simp only [testCount,TestInput,CandPin,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,
    records,Nat.zero_mul,Nat.add_zero,Nat.add_mul,Nat.mul_comm n j,Nat.mul_comm a j]

def slideTest :=
  Cmd.seq (family (testGates n p b a) k w)
    (attach (testLength n p b a q k) k w q (testCount n p b a 0) (n+a))

theorem test_room (j : ℕ) (hj : j ≤ k) :
    testCount n p b a j*q+(testGates n p b a j).length ≤ testLength n p b a q k := by
  have h := test_cap k n p b a q j hj
  rw [testBits,numberedBits,List.length_append,portBits_length] at h
  exact h

theorem slideTest_size :
    (slideTest k w q n p b a).size ≤
      let m := testLength n p b a q k
      2*k+1+w*(4*k+2)+(k+1)*(2*m+2)+1+
      (1+w*(2*m+4)+(2*m+1)+1+(2*(k+1)+1+w*(4*(k+1)+2)+2*(testCount n p b a k*q)+2)+1)+1 := by
  have h := attach_size (testLength n p b a q k) k w q (testCount n p b a 0) (n+a)
  rw [test_records] at h
  exact Nat.add_le_add (Nat.add_le_add (family_size _ k w (testLength n p b a q k)
    (fun j hj => (Nat.le_add_left ..).trans (test_room k q n p b a j hj))) h) le_rfl

theorem slideTest_uses {Q : FamilyRoom → Prop}
    (row : ∀ i ≤ k, Q (addrRow i)) (carry : Q (.inl (.inr ())))
    (word : ∀ i < w, Q (inputBit i)) (out : ∀ i < testLength n p b a q k, Q (output i)) :
    (slideTest k w q n p b a).Uses Q := by
  refine ⟨family_uses _ k w _ (fun j hj => (Nat.le_add_left ..).trans (test_room k q n p b a j hj))
    (fun i hi => row i hi.le) carry word out,attach_uses _ k w q _ _ row carry word ?_⟩
  rw [test_records,max_eq_left ((Nat.le_add_right ..).trans (test_room k q n p b a k le_rfl))]
  exact out

theorem slideTest_run (s : Store FamilyRoom) (j : ℕ)
    (hn : number ((addrWord w).map s) = j) (fit : j ≤ k) :
    ∃ t u, Runs (slideTest k w q n p b a) s t u ∧
      (u ≤ k+w*(2*k)+(testGates n p b a j).length+(k+1)+
        (w*(testLength n p b a q k+1)+testLength n p b a q k+
          (k+1+w*(2*(k+1))+testCount n p b a k*q))) ∧
      readImage t (testLength n p b a q j) = testBits n p b a q j := by
  obtain ⟨r,u,load,time,img,keep,_⟩ := family_run (testGates n p b a) k w s j hn fit
  have eq : (addrWord w).map r = (addrWord w).map s := by
    apply List.map_congr_left
    intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact keep i
  have h := attach_run (testLength n p b a q k) k w q (testCount n p b a 0) (n+a)
    r j (testGates n p b a j).length (by rw [eq,hn]) fit
  simp only [test_records] at h
  obtain ⟨t,v,move,cost,get,_⟩ := h (test_room k q n p b a j fit)
  refine ⟨t,_,load.seq move,Nat.add_le_add time cost,?_⟩
  change readImage r _ = _ at img
  rw [img] at get
  rw [testBits,numberedBits,portBits_rank]
  unfold testGates at get
  rw [netBits_length] at get
  exact get

end ATSPCore.Build
