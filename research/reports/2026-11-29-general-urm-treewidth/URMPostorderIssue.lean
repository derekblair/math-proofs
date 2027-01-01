import URMPostorderExpand

namespace URMForestLift.Reduction.Summary.Bits.Program.Post.Binary
open URMChoice
variable {b d w : ℕ}

abbrev Stack (b d w : ℕ) := List (Tape b d w)

def pair (z : Image b d w) (l r : Tape b d w) :=
  sweep (fun i => sweep (fetch z i) r) l

/-- The two control bits fix the wiring before processing any rows. -/
def issue (z : Image b d w) (args : Stack b d w) : Block (Tape b d w) :=
  match z.1, args with
  | (false,false), [] => fetch z 0 0
  | (false,true), [xs] => sweep (fun i => fetch z i 0) xs
  | (true,false), [r,l] | (true,true), [l,r] => pair z l r
  | _,_ => ⟨[],0⟩

def oneFee (b d w : ℕ) :=
  states b * (4*bankBits b d w + branches b * productFee b d w)
def twoFee (b d w : ℕ) :=
  states b * (oneFee b d w + states b * branches b * productFee b d w)
def issueFee (b d w : ℕ) := 4*bankBits b d w + oneFee b d w + twoFee b d w

theorem fetch_size (z : Image b d w) (i j : Address b) :
    (fetch z i j).bits.length = branches b ∧ (fetch z i j).gates ≤ 4*bankBits b d w :=
  ⟨by rw [fetch_bits,List.length_ofFn],fetch_le z i j⟩

theorem pair_size (z : Image b d w) (l r : Tape b d w)
    (hl : l.length = states b) (hr : r.length = states b) :
    (pair z l r).bits.length = attempts b ∧ (pair z l r).gates ≤ twoFee b d w := by
  have inner (i : Address b) :
      (sweep (fetch z i) r).bits.length = states b * branches b ∧
      (sweep (fetch z i) r).gates ≤ oneFee b d w := by
    simpa only [hr,oneFee] using sweep_size (fetch_size z i) r
  simpa only [hl,twoFee,pair,attempts] using sweep_size inner l

theorem issue_size (z : Image b d w) (args : Stack b d w)
    (ok : ∀ t ∈ args, t.length = states b) :
    (issue z args).bits.length ≤ attempts b ∧ (issue z args).gates ≤ issueFee b d w := by
  have pos : 1 ≤ states b := by
    change 0 < (4*b+2)^(15*b+2)
    positivity
  have a : branches b ≤ states b * branches b := le_mul_of_one_le_left (Nat.zero_le _) pos
  have c : states b * branches b ≤ attempts b := Nat.mul_le_mul_left _ a
  unfold issue issueFee
  split
  · have h := fetch_size z 0 0
    constructor <;> omega
  · rename_i xs _
    have h := sweep_size (fun i => fetch_size z i 0) xs
    have l : xs.length = states b := ok _ (by simp)
    rw [l] at h
    unfold oneFee
    constructor <;> omega
  · rename_i r l _
    have h := pair_size z l r (ok _ (by simp)) (ok _ (by simp))
    constructor <;> omega
  · rename_i l r _
    have h := pair_size z l r (ok _ (by simp)) (ok _ (by simp))
    constructor <;> omega
  · exact ⟨Nat.zero_le _,Nat.zero_le _⟩

variable (e : Book b)

noncomputable def frame (d w : ℕ) (xs : File b) :=
  fill (states b) (batch e d w xs)

theorem frame_length (d w : ℕ) (xs : File b) : (frame e d w xs).length = states b :=
  List.length_ofFn

theorem fetch_live (z : Bank b d w) (hz : Short z) (i j : Address b) :
    live (fetch (image z) i j).bits = z.rows i j := by
  rw [fetch_bits]
  exact live_fill (hz i j)

theorem sweep_frame (xs : File b) (ok : Fits d w (states b) xs)
    (g : State b → File b) (f : Address b → Block (Tape b d w))
    (h : ∀ u, Good u → live (f (e.addr u)).bits = batch e d w (g u)) :
    live (sweep f (frame e d w xs)).bits = batch e d w (bindRows xs g) :=
  sweep_live e _ _ _ _ (live_fill (by simpa only [batch,List.length_map] using ok.1))
    (fun p hp => (ok.2 p hp).1) h

theorem pair_live (l r : File b) (side : Bool) (g : State b → State b → File b)
    (hl : Fits d w (states b) l) (hr : Fits d w (states b) r)
    (hz : Short (bank e d w (.two side g))) :
    live (pair (image (bank e d w (.two side g))) (frame e d w l) (frame e d w r)).bits =
      batch e d w (bindRows l fun u => bindRows r (g u)) := by
  refine sweep_frame e l hl _ _ fun u hu => sweep_frame e r hr _ _ fun v hv => ?_
  rw [fetch_live _ hz]
  simp only [bank,e.recover u hu,e.recover v hv]

theorem issue_live {op : Inst b} {args : List (File b)} {xs : File b}
    (hz : Short (bank e d w op)) (ok : ∀ t ∈ args, Fits d w (states b) t)
    (reduce : Postorder.fire op args = some xs) :
    live (issue (image (bank e d w op)) (args.map (frame e d w))).bits = batch e d w xs := by
  rcases args with _ | ⟨a, _ | ⟨c, _ | ⟨j, t⟩⟩⟩ <;> cases op with
  | start ys =>
    simp only [Postorder.fire,Option.some.injEq,reduceCtorEq] at reduce
    all_goals subst xs; exact fetch_live _ hz 0 0
  | one g =>
    simp only [Postorder.fire,Option.some.injEq,reduceCtorEq] at reduce
    all_goals
      subst xs
      refine sweep_frame e a (ok a (by simp)) g
        (fun i => fetch (image (bank e d w (.one g))) i 0) fun u hu => ?_
      rw [fetch_live _ hz]
      simp only [bank,e.recover u hu]
  | two side g =>
    cases side <;> simp only [Postorder.fire,Option.some.injEq,reduceCtorEq] at reduce
    all_goals
      subst xs
      first
      | exact pair_live e c a false g (ok c (by simp)) (ok a (by simp)) hz
      | exact pair_live e a c true g (ok a (by simp)) (ok c (by simp)) hz

end URMForestLift.Reduction.Summary.Bits.Program.Post.Binary

#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.fetch_size
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.pair_size
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.issue_size
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.frame_length
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.fetch_live
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.sweep_frame
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.pair_live
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.issue_live
