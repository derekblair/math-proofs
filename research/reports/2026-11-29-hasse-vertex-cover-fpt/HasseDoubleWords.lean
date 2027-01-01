import HasseDoubleCoverage

/-! Derive the live word and the failed read for each of the fifteen
loops directly from the original packet expansion. All list indexing
below uses lengths and offsets, never a reduction of the large rows. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.Doubling
open HasseVertexCoverFPT Replay.Batch Packed
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

def height (u : ℕ) := 66283^3*2^u
def start (u : ℕ) := 582446611078478 + 5*(66283^3*(2^u-1)+u)

def liveWord : ℕ → ℕ
  | 0 | 2 => 199
  | 1 | 3 => 39
  | _ => 7

private theorem left {xs ys : List ℕ} {i z : ℕ} (ok : xs[i]? = some z) :
    (xs ++ ys)[i]? = some z := by
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp ok).1,ok]

private theorem right {xs ys : List ℕ} {i z : ℕ} (ok : ys[i]? = some z) :
    (xs ++ ys)[xs.length+i]? = some z := by
  rw [List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left,ok]

private theorem align {xs : List ℕ} {i j z : ℕ} (ok : xs[i]? = some z) (pos : j = i) :
    xs[j]? = some z := pos.symm ▸ ok

private theorem run_length (n z : ℕ) : (runWords n z).length = n+1 := by
  simp [runWords]

private theorem hit (n j z : ℕ) (le : j ≤ n) :
    (runWords n z)[j]? = some (if j < n then z else 5) := by
  unfold runWords
  by_cases live : j < n
  · rw [ite_eq_left live,List.getElem?_append_left (by simpa using live),
      List.getElem?_eq_getElem (by simpa using live),List.getElem_replicate]
  · rewrite [ite_eq_right live,List.getElem?_append_right (by rw [List.length_replicate]; omega),
      List.length_replicate,show j-n = 0 by omega]; rfl

theorem twice_at (n k j : ℕ) (loop : k < 5) (le : j ≤ n) :
    (twiceWords n)[k*(n+1)+j]? = some (if j < n then liveWord k else 5) := by
  unfold twiceWords copyWords
  interval_cases k
  · refine align (left (left (hit n j 199 le))) ?_
    omega
  · refine align (left (right (hit n j 39 le))) ?_
    rw [run_length]
    omega
  · refine align (right (left (left (hit n j 199 le)))) ?_
    simp only [List.length_append,run_length]
    omega
  · refine align (right (left (right (hit n j 39 le)))) ?_
    simp only [List.length_append,run_length]
    omega
  · refine align (right (right (hit n j 7 le))) ?_
    simp only [List.length_append,run_length]
    omega

private def earlierWords (m : ℕ) :=
  ((((copyWords 0 ++ [9]) ++ productWords m 1) ++ copyWords m) ++
    productWords m m) ++ productWords (m*m) m

private theorem earlier_length : (earlierWords 66283).length = 582446609986315 := by
  simp only [earlierWords,productWords,copyWords,List.length_append,turns_length,
    List.length_cons,List.length_nil,run_length] <;> decide +kernel

private theorem five (n : ℕ) : (twiceWords n).length = 5*(n+1) := by
  simp only [twiceWords,copyWords,List.length_append,run_length]
  omega

private theorem at_level {u j z : ℕ} (level : u < 3) (ok : (twiceWords (height u))[j]? = some z) :
    (widthWords 66283 0)[start u+j-widthBoundary 0]? = some z := by
  let m := 66283
  let c := m*m*m
  let rest := runWords (m*m) 7 ++ runWords m 7 ++ runWords m 7 ++ runWords 1 7 ++ runWords m 7
  have layout : widthWords 66283 0 =
      (((earlierWords m ++ twiceWords c) ++ twiceWords (2*c)) ++ twiceWords (2*(2*c))) ++ rest := by
    dsimp only [widthWords,earlierWords,rest,m,c]
    simp only [List.append_assoc] <;> rfl
  have first : widthBoundary 0 = 1092163 := by decide +kernel
  have pre : (earlierWords m).length = 582446609986315 := earlier_length
  rw [layout,first]
  apply left
  interval_cases u
  · refine align (left (left (right ok))) ?_
    rw [pre]
    norm_num [start] <;> omega
  · refine align (left (right ok)) ?_
    rw [List.length_append,pre,five]
    norm_num [start,c,m] <;> omega
  · refine align (right ok) ?_
    simp only [List.length_append,pre,five]
    norm_num [start,c,m] <;> omega

theorem loop_word (u k j : ℕ) (level : u < 3) (loop : k < 5) (le : j ≤ height u) :
    Cube.want (start u + k*(height u+1) + j) = if j < height u then liveWord k else 5 := by
  have found := at_level level (twice_at (height u) k j loop le)
  rewrite [Cube.want,WidthPackets.readWord_eq,WidthPackets.plan_words 66283 (by decide),
    Nat.add_assoc,found]; rfl

end HasseCounting.Stack.SampleSweep.Segment.Witness.Doubling
