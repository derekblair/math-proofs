import MathProofs.ATSPCore.CellSlide

/-! Bounded tabulation over independent binary dimensions. A branch may
reuse the selector's scratch immediately after its last test. -/
namespace ATSPCore.Build
open Cells Meter Circuit

def dimWord (w i : ℕ) := (List.range w).map fun j => inputBit (i*w+j)

def dimensions (k w : ℕ) : ℕ → (List ℕ → List Bool) → Cmd FamilyRoom
  | 0, f => putBits (f [])
  | d+1, f =>
    .seq (binaryCmd addrRow (.inl (.inr ())) k (dimWord w d))
      (pickCmd addrRow (fun j => dimensions k w d (fun xs => f (j::xs))) 0 k)

def dimSize (k w m : ℕ) : ℕ → ℕ
  | 0 => 2*m+1
  | d+1 => 2*k+1+w*(4*k+2)+(k+1)*(dimSize k w m d+1)+1

def Encodes (s : Store FamilyRoom) (w : ℕ) : List ℕ → Prop
  | [] => True
  | j::xs => number ((dimWord w xs.length).map s) = j ∧ Encodes s w xs

variable (k w : ℕ)

theorem dimensions_bound (m d : ℕ) (f : List ℕ → List Bool)
    (cap : ∀ xs : List ℕ, xs.length = d → (∀ j ∈ xs, j ≤ k) → (f xs).length ≤ m)
    {Q : FamilyRoom → Prop} (row : ∀ i < k, Q (addrRow i)) (carry : Q (.inl (.inr ())))
    (word : ∀ i < d*w, Q (inputBit i)) (out : ∀ i < m, Q (output i)) :
    (dimensions k w d f).size ≤ dimSize k w m d ∧ (dimensions k w d f).Uses Q := by
  induction d generalizing f with
  | zero =>
    have h := cap [] rfl (by simp)
    constructor
    · simp only [dimensions,dimSize,putBits,size_each_gate,List.length_range]
      omega
    · apply uses_each.mpr
      intro i hi
      have a := out i ((List.mem_range.mp hi).trans_le h)
      exact ⟨a,a,a⟩
  | succ d ih =>
    rw [Nat.succ_mul] at word
    have sub (j : ℕ) (hj : j ≤ k) := ih (fun xs => f (j::xs))
      (fun xs len ok => cap _ (by simp [len]) (by simp [hj]; exact ok))
      (fun i hi => word i (by omega))
    constructor
    · have h := size_binary (A := FamilyRoom) addrRow (.inl (.inr ())) k (dimWord w d)
      rw [show (dimWord w d).length = w by simp [dimWord]] at h
      have g := size_pick (A := FamilyRoom) addrRow
        (fun j => dimensions k w d (fun xs => f (j::xs))) (B := dimSize k w m d)
        k 0 (fun j _ hj => (sub j (by omega)).1)
      simp only [dimensions,Cmd.size,dimSize]
      omega
    · refine ⟨uses_binary row carry _ ?_,uses_pick k 0 (fun j _ hj => row j (by omega))
        (fun j _ hj => (sub j (by omega)).2)⟩
      intro a ha
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
      exact word _ (Nat.add_lt_add_left (List.mem_range.mp hi) _)

theorem dimensions_run (xs : List ℕ) (f : List ℕ → List Bool) (s : Store FamilyRoom)
    (enc : Encodes s w xs) (fit : ∀ j ∈ xs, j ≤ k) :
    ∃ t u, Runs (dimensions k w xs.length f) s t u ∧
      u ≤ (f xs).length + xs.length*(k+w*(2*k)+(k+1)) ∧
      readImage t (f xs).length = f xs ∧ (∀ i, t (inputBit i) = s (inputBit i)) ∧
      ∀ i ≥ (f xs).length, t (output i) = s (output i) := by
  induction xs generalizing s f with
  | nil =>
    obtain ⟨t,load,out,far⟩ := each_gates (List.range (f []).length)
      (fun i _ _ => (f [])[i]?.getD false) output output output List.nodup_range
      (fun i _ j _ ne => by simp [output,dest,ne]) s
    rw [List.length_range] at load
    refine ⟨t,_,load,by simp,?_,fun i => far _ (fun _ _ => by simp [output,dest,inputBit]),?_⟩
    · apply List.ext_getElem (by simp [readImage])
      intro i _ hi
      simp [readImage,out i (List.mem_range.mpr hi),List.getElem?_eq_getElem hi]
    · intro i hi
      exact far _ (fun j hj => by
        have := List.mem_range.mp hj
        simp [output,dest,show j ≠ i by omega])
  | cons j xs ih =>
    rw [Encodes] at enc
    let carry : FamilyRoom := .inl (.inr ())
    have inj : ∀ i j, addrRow (B := ℕ) (k := 0) i = addrRow j → i = j := by simp [addrRow]
    have lanes : ∀ a ∈ dimWord w xs.length, Lane addrRow carry a := by
      intro a ha
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
      exact ⟨inj,fun _ => by simp [addrRow,carry],fun _ => by simp [addrRow,inputBit],
        by simp [carry,inputBit]⟩
    obtain ⟨r,u,run,hu,val,keep⟩ := binary_run k inj _ lanes s
    rw [enc.1] at val
    simp only [dimWord,List.length_map,List.length_range] at hu
    have same (i : ℕ) : r (inputBit i) = s (inputBit i) :=
      keep _ (fun _ _ => by simp [addrRow,inputBit]) (by simp [carry,inputBit])
    have eq (l : List ℕ) : Encodes r w l ↔ Encodes s w l := by
      induction l with
      | nil => rfl
      | cons a l h => simp only [Encodes,h,dimWord,List.map_map,Function.comp_def,same]
    obtain ⟨t,v,body,cost,img,inputs,tail⟩ := ih (fun l => f (j::l)) r
      ((eq xs).mpr enc.2) (fun i hi => fit i (List.mem_cons_of_mem _ hi))
    obtain ⟨b,hb,pick⟩ := pick_run addrRow
      (fun a => dimensions k w xs.length (fun l => f (a::l))) j k 0 r t v
      (Nat.zero_le _) (fun i _ hi => val i (by omega)) (by
        rw [Nat.zero_add k,min_eq_left (fit j (by simp))]
        exact body)
    rw [List.length_cons,Nat.succ_mul]
    refine ⟨t,_,run.seq pick,by omega,img,fun i => (inputs i).trans (same i),fun i hi => ?_⟩
    exact (tail i hi).trans (keep _ (fun _ _ => by simp [addrRow,output,dest])
      (by simp [carry,output,dest]))

/-- Label count, port count, price width, type count, position count. -/
def candidateTable (q : ℕ) : List ℕ → List Bool
  | [n,p,b,a,j] => testBits n p b a q j
  | _ => []

def candidateWriter (q : ℕ) := dimensions k w 5 (candidateTable q)

theorem candidateWriter_bound (q : ℕ) {Q : FamilyRoom → Prop}
    (row : ∀ i < k, Q (addrRow i)) (carry : Q (.inl (.inr ())))
    (word : ∀ i < 5*w, Q (inputBit i)) (out : ∀ i < testLength k k k k q k, Q (output i)) :
    (candidateWriter k w q).size ≤ dimSize k w (testLength k k k k q k) 5 ∧
      (candidateWriter k w q).Uses Q := by
  refine dimensions_bound k w _ 5 _ ?_ row carry word out
  rintro (_|⟨n,_|⟨p,_|⟨b,_|⟨a,_|⟨j,_|⟨x,xs⟩⟩⟩⟩⟩⟩) len fit <;> try simp at len
  simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq] at fit
  obtain ⟨hn,hp,hb,ha,hj⟩ := fit
  rw [candidateTable,testBits_length]
  simp only [testLength,TestInput,CandPin,Fintype.card_sum,Fintype.card_prod,Fintype.card_option,Fintype.card_fin]
  unfold netSize candCost candBaseCost candSetCost candTypeCost distinctCost sameCost
    allCost rectSCost triSCost pairEqCost tripleEqCost wordEqCost sum3 sum2 addCost
  gcongr

theorem candidateWriter_run (q n p b a j : ℕ) (s : Store FamilyRoom)
    (enc : Encodes s w [n,p,b,a,j]) (fit : ∀ i ∈ [n,p,b,a,j], i ≤ k) :
    ∃ t u, Runs (candidateWriter k w q) s t u ∧
      u ≤ testLength n p b a q j + 5*(k+w*(2*k)+(k+1)) ∧
      readImage t (testLength n p b a q j) = testBits n p b a q j ∧
      (∀ i, t (inputBit i) = s (inputBit i)) ∧
      ∀ i ≥ testLength n p b a q j, t (output i) = s (output i) := by
  simpa only [candidateWriter,candidateTable,testBits_length,List.length_cons,List.length_nil]
    using dimensions_run k w _ (candidateTable q) s enc fit


/-- A tree followed by a numbered candidate program. The tree boundary
is computed from the dimensions and does not require a delimiter. -/
def pairedTable (q : ℕ) (room slots width : List ℕ → ℕ)
    (tree : (l : List ℕ) → Cmd (Fin (room l))) (l : List ℕ) :=
  treeBits (slots l) (width l) (tree l) ++ candidateTable q l

theorem paired_run (q n p b a j : ℕ) (room slots width : List ℕ → ℕ)
    (tree : (l : List ℕ) → Cmd (Fin (room l))) (s : Store FamilyRoom)
    (enc : Encodes s w [n,p,b,a,j]) (fit : ∀ i ∈ [n,p,b,a,j], i ≤ k)
    (bound : Fintype.card (TestInput n p b j a) ≤ 2^q) :
    let l := [n,p,b,a,j]
    let m := treeCount (room l) (slots l) (width l) + testLength n p b a q j
    (tree l).size ≤ slots l → (tree l).top ≤ 2^(width l) →
    ∃ t u, Runs (dimensions k w 5 (pairedTable q room slots width tree)) s t u ∧
      u ≤ m + 5*(k+w*(2*k)+(k+1)) ∧
      ∀ (r : Cmd (Fin (room l))) (e : TestInput n p b j a → ℕ)
        (c : Net (TestInput n p b j a) (CandOut (Fin n))),
        r.size ≤ slots l → r.top ≤ 2^(width l) → (∀ i, e i < 2^q) →
        c.ops.length ≤ candCost n j a b →
        (readImage t m = treeBits (slots l) (width l) r ++ numberedBits (candCost n j a b) q e c ↔
          r = tree l ∧ e = rank ∧ c = candNet (Fin n) (Fin p) b j a) := by
  intro l m hs ht
  obtain ⟨t,u,run,cost,img,_⟩ := dimensions_run k w l (pairedTable q room slots width tree) s enc fit
  have len : (pairedTable q room slots width tree l).length = m := by
    rw [pairedTable,List.length_append,treeBits_length]
    exact congrArg (_ + ·) (testBits_length n p b a q j)
  rw [len] at cost img
  refine ⟨t,u,run,cost,fun r e c hr hv he hc => ?_⟩
  rw [img,pairedTable]
  constructor
  · intro eq
    have same : (treeBits (slots l) (width l) (tree l)).length =
        (treeBits (slots l) (width l) r).length := by rw [treeBits_length,treeBits_length]
    refine ⟨treeBits_unique _ _ hr hs hv ht (List.append_inj_left eq same).symm,
      numbered_unique _ _ _ bound he hc ?_ (List.append_inj_right eq same).symm⟩
    simpa only [Fintype.card_fin] using cand_size (Fin n) (Fin p) b j a
  · rintro ⟨rfl,rfl,rfl⟩
    rfl

end ATSPCore.Build
