import MathProofs.CompressedJump.Blocks
import MathProofs.CompressedJump.Priority

/-! # Reducing interpolation to at most two letters per type on average -/
namespace CompressedJump
variable {α : Type*} [PartialOrder α] [DecidableLE α] [DecidableEq α]

theorem clean_length (w : List α) (h : Legal w) (clean : Clean w) :
    w.length ≤ jumps w + w.dedup.length := by
  induction w with
  | nil => simp
  | cons a w ih =>
    cases w with
    | nil => simp
    | cons b w =>
      have ne := clean.1
      specialize ih (legal_cons.mp h).2 clean.2
      simp only [jumps,score_cons,show ∀ y : α, edge none y = 0 from fun _ => rfl] at ih ⊢
      by_cases ab : a ≤ b
      · have out : a ∉ b :: w := fun ha =>
          (Priority.available_head (legal_cons.mp h).2).2 _ ha (lt_of_le_of_ne ab ne)
        rw [List.dedup_cons_of_notMem out]
        simp only [List.length_cons] at ih ⊢
        omega
      · have sz := type_bound (List.subset_cons_of_subset a (List.Subset.refl (b :: w)))
        rw [show edge (some a) b = 1 by simp [edge,ab],List.length_cons]
        omega

/-- Keep the runs through the target jump, then one copy per type
missing from the prefix. Every type survives. -/
theorem sample (p : Option α) (w : List α) (t : Nat) (hw : Legal w) (hi : t ≤ score p w) :
    ∃ s, s.Sublist w ∧ w ⊆ s ∧ t ≤ score p s ∧ s.length ≤ t + w.dedup.length := by
  obtain ⟨u,v,e,pre⟩ := score_cut p w t hi
  subst w
  obtain ⟨x,hx,sub,cover,eq⟩ := shrink u
  have h := clean_length x ((legal_append.mp hw).1.sub sub) hx
  have ex := (jumps_le p x).trans (eq.cost p).le
  let y := v.dedup.filter (fun a => decide (a ∉ x))
  have sy : y.Sublist v := (List.filter_sublist).trans (List.dedup_sublist _)
  have nd : (x.dedup ++ y).Nodup := by
    refine List.nodup_append.mpr ⟨List.nodup_dedup _,(List.nodup_dedup _).filter _,?_⟩
    rintro a ha _ hb rfl
    exact (of_decide_eq_true (List.mem_filter.mp hb).2) (List.mem_dedup.mp ha)
  have sz := nd.length_le_of_subset (l₂ := (u ++ v).dedup) (by
    intro a ha
    apply List.mem_dedup.mpr
    rcases List.mem_append.mp ha with h | h
    · exact List.mem_append_left _ (sub.subset (List.mem_dedup.mp h))
    · exact List.mem_append_right _ (sy.subset h))
  rw [List.length_append] at sz
  refine ⟨x ++ y,sub.append sy,?_,?_,?_⟩
  · intro a ha
    by_cases ax : a ∈ x
    · exact List.mem_append_left _ ax
    have av := (List.mem_append.mp ha).resolve_left (fun au => ax (cover au))
    exact List.mem_append_right _ (List.mem_filter.mpr ⟨List.mem_dedup.mpr av,decide_eq_true ax⟩)
  · rw [score_append,eq.cost,pre]; omega
  · rw [List.length_append]; omega

/-- Emit the deficit of a type in its final run, by a single power. -/
def fill (D : α → Nat) : List α → Code α
  | [] => []
  | x :: v => ([x],(if x ∈ v then 0 else D x)+1) :: fill D v

theorem fill_spec (D : α → Nat) (w : List α) (h : Legal w) :
    Narrow 1 (fill D w) ∧ (fill D w).length = w.length ∧
    Legal (decode (fill D w)) ∧ (∀ p, scan p (fill D w) = score p w) ∧
    (∀ a, (decode (fill D w)).count a = w.count a + if a ∈ w then D a else 0) := by
  induction w with
  | nil => simp [fill,Narrow,scan]
  | cons x w ih =>
    obtain ⟨nw,len,ok,sc,cnt⟩ := ih (legal_cons.mp h).2
    let n := if x ∈ w then 0 else D x
    have rep : copies [x] (n+1) = List.replicate (n+1) x := by
      generalize n+1 = m
      induction m with
      | zero => rfl
      | succ m ih => rw [copies_front,ih,List.replicate_succ]; rfl
    rw [fill]
    refine ⟨narrow_cons.mpr ⟨by simp,nw⟩,by simp [len],?_,?_,?_⟩
    · rw [decode_cons,rep,legal_append]
      refine ⟨?_,ok,?_⟩
      · apply List.pairwise_replicate.mpr
        exact .inr (lt_irrefl _)
      intro a ha b hb
      have mem : b ∈ w := by
        by_contra out
        have := List.count_pos_iff.mpr hb
        rw [cnt,ite_eq_right out,List.count_eq_zero_of_not_mem out] at this
        omega
      rw [(List.mem_replicate.mp ha).2]
      exact (legal_cons.mp h).1 b mem
    · intro p
      rw [scan_eq,decode_cons,rep,repeated,score_cons,← scan_eq,sc,score_cons]
    · intro a
      rw [decode_cons,List.count_append,copies_count,cnt]
      by_cases e : x = a
      · subst a; by_cases hx : x ∈ w <;> simp [hx] <;> omega
      · simp [e,Ne.symm e]

/-- A grouped low order and a high suffix reduce to a pair of short
words. Any interpolant of those words has a direct lift to full counts. -/
theorem small_bracket (p : Option α) (u w : List α) (t : Nat)
    (hu : Legal u) (nd : u.Nodup) (same : ∀ a, a ∈ u ↔ a ∈ w)
    (hw : Legal w) (lo : score p u ≤ t) (hi : t ≤ score p w) :
    ∃ l s, Legal l ∧ Legal s ∧ l.Perm s ∧ s.Sublist w ∧
      s.length ≤ t + w.dedup.length ∧ score p l ≤ t ∧ t ≤ score p s ∧
      ∀ v, Legal v → v.Perm s → score p v = t →
        let c := fill (fun a => w.count a - s.count a) v
        Narrow 1 c ∧ c.length = s.length ∧ Legal (decode c) ∧
        (decode c).Perm w ∧ scan p c = t := by
  obtain ⟨s,sub,cover,high,len⟩ := sample p w t hw hi
  let M := fun a => s.count a
  have pos (a) (ha : a ∈ u) : 0 < M a := List.count_pos_iff.mpr (cover ((same _).mp ha))
  have e : (inflate M u).Perm s := by
    apply List.perm_iff_count.mpr
    intro a
    rw [inflate_count]
    by_cases h : a ∈ u
    · rw [nd.count_of_mem h,Nat.one_mul]
    · have out : a ∉ s := fun m => h ((same _).mpr (sub.subset m))
      simp [List.count_eq_zero_of_not_mem h,List.count_eq_zero_of_not_mem out]
  refine ⟨inflate M u,s,inflate_legal _ hu,hw.sub sub,e,sub,len,?_,high,?_⟩
  · rw [inflate_score M u pos]; exact lo
  intro v hv ev sv
  obtain ⟨n,b,g,sc,cnt⟩ := fill_spec (fun a => w.count a - s.count a) v hv
  refine ⟨n,b.trans ev.length_eq,g,List.perm_iff_count.mpr ?_,(sc p).trans sv⟩
  intro a
  simp only [cnt,ev.count_eq,ev.mem_iff]
  by_cases m : a ∈ s
  · rw [ite_eq_left m]; have := sub.count_le a; omega
  · have out : a ∉ w := fun h => m (cover h)
    simp [m,List.count_eq_zero_of_not_mem out,List.count_eq_zero_of_not_mem m]

/-- With a residual target at most q, only a 2q-letter interpolation
instance is needed, independent of the residual multiplicities. -/
theorem small_target (p : Option α) (u w : List α) (t q : Nat)
    (hu : Legal u) (nd : u.Nodup) (same : ∀ a, a ∈ u ↔ a ∈ w)
    (hw : Legal w) (lo : score p u ≤ t) (hi : t ≤ score p w)
    (size : w.dedup.length ≤ q) (small : t ≤ q) :
    ∃ s v, s.Sublist w ∧ v.Perm s ∧ v.length ≤ 2*q ∧ Legal v ∧ score p v = t ∧
      let c := fill (fun a => w.count a - s.count a) v
      Narrow 1 c ∧ c.length ≤ 2*q ∧ Legal (decode c) ∧ (decode c).Perm w ∧ scan p c = t := by
  obtain ⟨l,s,hl,hs,e,sub,len,low,high,lift⟩ := small_bracket p u w t hu nd same hw lo hi
  obtain ⟨v,hv,ev,sv⟩ := interval l s p t hl hs e low high
  have eq := ev.trans e
  obtain ⟨n,b,g,z,c⟩ := lift v hv eq sv
  exact ⟨s,v,sub,eq,eq.length_eq.le.trans (by omega),hv,sv,n,b.le.trans (by omega),g,z,c⟩

end CompressedJump
