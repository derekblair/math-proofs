
namespace TokushigeFiveBlocks
theorem covered_anchored_support (edge : Roster) (support : List Nat)
    (hcheck : Covers edge [0] nonzeroCodes 9)
    (hn : support.Nodup) (h0 : 0 ∈ support) (hr : ∀ i ∈ support, i<27)
    (hsize : 10 ≤ support.length) :
    ∃ i b, edge i=some b ∧ ∀ x ∈ b, x ∈ support := by
  let u := nonzeroCodes.filter (fun x => support.contains x)
  have hu : u.Sublist nonzeroCodes := List.filter_sublist
  have hnu : u.Nodup := hu.nodup nonzeroCodes_nodup
  have hmem (x : Nat) : x ∈ u ↔ x ∈ support ∧ x ≠ 0 := by
    simp only [u,List.mem_filter,List.contains_iff_mem,nonzeroCodes_mem]
    constructor
    · intro h
      exact ⟨h.2, by omega⟩
    · intro h
      exact ⟨⟨by omega,hr x h.1⟩,h.1⟩
  have hn0 : (0::u).Nodup := List.nodup_cons.mpr ⟨fun h => (hmem 0).mp h |>.2 rfl,hnu⟩
  have hlen : (0::u).length=support.length := by
    apply nodup_len_of_mem_iff _ _ hn0 hn
    intro x
    rw [List.mem_cons,hmem]
    by_cases hx : x=0
    · subst x; simp [h0]
    · simp [hx]
  have h9 : 9≤u.length := by simp only [List.length_cons] at hlen; omega
  let picked := u.take 9
  have hp : picked.Sublist nonzeroCodes := (List.take_sublist 9 u).trans hu
  have hplen : picked.length=9 := by simp [picked,Nat.min_eq_left h9]
  have hN : picked.Nodup := (List.take_sublist 9 u).nodup hnu
  obtain ⟨i,b,hi,hb⟩ := hcheck picked hN hp.subset hplen
  refine ⟨i,b,hi,?_⟩
  intro x hx
  rcases List.mem_append.mp (hb hx) with h | h
  · exact (hmem x).mp ((List.take_sublist 9 u).subset h) |>.1
  · have he : x=0 := by simpa using h
    simpa [he] using h0

theorem covered_translated_support (edge : Roster) (support : List Nat)
    (hcheck : Covers edge [0] nonzeroCodes 9)
    (hn : support.Nodup) (hr : ∀ i ∈ support, i<27) (hsize : 10≤support.length) :
    ∃ a ∈ support, ∃ i b, edge i=some b ∧
      (∀ x ∈ b, x<27) ∧ (∀ x ∈ b, codeShift true a x ∈ support) := by
  cases support with
  | nil => simp at hsize
  | cons a s =>
    let sup := a::s
    let u := sup.map (codeShift false a)
    have ha : a∈sup := by simp [sup]
    have hla : a<27 := hr a ha
    have hu0 : 0∈u := List.mem_map.mpr ⟨a,ha,codeShift_center a⟩
    have hun : u.Nodup := by
      apply List.pairwise_map.mpr
      apply List.Pairwise.imp_of_mem _ hn
      intro x y hx hy hneq he
      apply hneq
      have hc := congrArg (codeShift true a) he
      rwa [codeShift_cancel a x hla (hr x hx),codeShift_cancel a y hla (hr y hy)] at hc
    have huLen : 10≤u.length := by simpa [u,sup] using hsize
    have hur (v : Nat) (h : v∈u) : v<27 := by
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp h
      exact codeShift_bound _ _ _
    obtain ⟨i,b,hi,hb⟩ := covered_anchored_support edge u hcheck hun hu0 hur huLen
    refine ⟨a,ha,i,b,hi,fun x hx => hur x (hb x hx),?_⟩
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp (hb x hx)
    simpa only [codeShift_cancel a y hla (hr y hy)] using hy


#print axioms covered_translated_support
end TokushigeFiveBlocks
