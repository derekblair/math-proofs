import MathProofs.DyadicRank.PairAlphabet
import MathProofs.DyadicRank.StackSurvey

/-! Size the shared store before the first prime. Count a stop after
every formula, but reserve nothing for an empty family. -/
noncomputable section
namespace DyadicRank.Tape.Ram
open Arena Cache.Slots.Deferred Formula
variable {I J : Type} {L : ℕ}

def tick (u : Word L × ℕ) : Word L × ℕ :=
  let v := advance L u.1.val 1
  (v.1,u.2+v.2)

theorem tick_spec (u : Word L × ℕ) (h : u.1.val+1 < 2^L) :
    (tick u).1.val = u.1.val+1 ∧ (tick u).2 = u.2+L := by
  have ha := advance_spec h
  exact ⟨ha.2,congrArg (u.2 + ·) (congrArg Prod.snd ha.1)⟩

def countOps : Formula I → Word L × ℕ → Word L × ℕ
  | .lit _, u => tick u
  | .leaf _, u => tick (tick u)
  | .node _ f g, u => tick (countOps g (countOps f u))

theorem countOps_spec (f : Formula I) (u : Word L × ℕ) (h : u.1.val+f.size < 2^L) :
    let v := countOps f u
    v.1.val = u.1.val+f.size ∧ v.2 = u.2+f.size*L := by
  induction f generalizing u with
  | lit z =>
    rw [size] at h
    simpa only [countOps,size,one_mul] using tick_spec u h
  | leaf i =>
    rw [size] at h
    obtain ⟨ha,ca⟩ := tick_spec u (by omega)
    obtain ⟨hb,cb⟩ := tick_spec (tick u) (by omega)
    refine ⟨hb.trans ?_,cb.trans ?_⟩
    · rw [ha,size]
    · rw [ca,size,two_mul,add_assoc]
  | node m f g hf hg =>
    rw [size] at h
    obtain ⟨ha,ca⟩ := hf u (by omega)
    obtain ⟨hb,cb⟩ := hg (countOps f u) (by omega)
    obtain ⟨he,ce⟩ := tick_spec (countOps g (countOps f u)) (by omega)
    refine ⟨he.trans ?_,ce.trans ?_⟩
    · rw [hb,ha,size,add_assoc u.1.val f.size g.size,add_assoc]
    · rw [cb,ca,size,Nat.add_mul,Nat.add_mul,one_mul]
      omega

def room (f : J → Formula I) : List J → ℕ
  | [] => 0
  | j::js => max ((f j).size+1) (room f js)

theorem room_iff (f : J → Formula I) (js : List J) (d : ℕ) :
    room f js ≤ d ↔ ∀ j ∈ js, (f j).size < d := by
  induction js with
  | nil => simp [room]
  | cons j js ih =>
    rw [room,max_le_iff,ih]
    constructor
    · rintro ⟨hj,hs⟩ i hi
      rcases List.mem_cons.mp hi with rfl | ht
      · exact hj
      · exact hs i ht
    · intro hs
      exact ⟨hs j List.mem_cons_self,fun i hi => hs i (List.mem_cons_of_mem _ hi)⟩

theorem room_le_sum (f : J → Formula I) (js : List J) :
    room f js ≤ (js.map fun j => (f j).size+1).sum := by
  induction js with
  | nil => exact le_rfl
  | cons j js ih =>
    rw [room,List.map_cons,List.sum_cons]
    exact max_le (Nat.le_add_right _ _) (ih.trans (Nat.le_add_left _ _))

def includePart (u v : Word L × ℕ) : Word L × ℕ :=
  let z := BufferStack.observe L u.1.val v.1.val
  (narrow L z.1,u.2+(v.2+z.2+1))

def measureParts (L : ℕ) (f : J → Formula I) : List J → Word L × ℕ
  | [] => (narrow L 0,1)
  | j::js =>
    let u := measureParts L f js
    let v := tick (countOps (f j) (narrow L 0,0))
    includePart u v

theorem measureParts_spec (f : J → Formula I) (js : List J) (h : room f js < 2^L) :
    let u := measureParts L f js
    u.1.val = room f js ∧
      u.2 = 1 + (js.map fun j => ((f j).size+1)*L + (2*(L+1)+1)).sum := by
  have hz : (narrow L 0).val = 0 := narrow_ok _ _ (by positivity)
  induction js with
  | nil => exact ⟨hz,rfl⟩
  | cons j js ih =>
    rw [room] at h
    obtain ⟨hu,cu⟩ := ih (by omega)
    let w : Word L × ℕ := (narrow L 0,0)
    have hw : w.1.val = 0 := hz
    obtain ⟨ha,ca⟩ := countOps_spec (f j) w (by rw [hw]; omega)
    obtain ⟨hv,cv⟩ := tick_spec (countOps (f j) w) (by omega)
    have hv' : (tick (countOps (f j) w)).1.val = (f j).size+1 := by omega
    have cv' : (tick (countOps (f j) w)).2 = ((f j).size+1)*L := by
      rw [cv,ca,Nat.succ_mul (f j).size L]
      exact congrArg (· + L) (Nat.zero_add _)
    have he := BufferStack.observe_spec (L := L) (high := room f js) (top := (f j).size+1)
      (by omega) (by omega)
    dsimp only [w] at hv' cv'
    simp only [measureParts,includePart,hu,cu,hv',cv',he,room,List.map_cons,List.sum_cons]
    refine ⟨?_,by omega⟩
    rw [narrow_ok L (max (room f js) ((f j).size+1)) (by omega),max_comm]

end DyadicRank.Tape.Ram
