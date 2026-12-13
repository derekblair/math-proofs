import MathProofs.CompressedJump.Padding

/-! # Quadratic flat-power witnesses for every attainable jump score -/
namespace CompressedJump
variable {α : Type*} [DecidableEq α]

/-- Cut just before the first last occurrence. Every letter to the left
is still represented on the right. -/
theorem first_final (w : List α) (hw : w ≠ []) :
    ∃ u x v, w = u ++ x :: v ∧ u ⊆ x :: v ∧ x ∉ v := by
  induction w with
  | nil => contradiction
  | cons a w ih =>
    by_cases mem : a ∈ w
    · obtain ⟨u,x,v,e,sub,out⟩ := ih (List.ne_nil_of_mem mem)
      refine ⟨a :: u,x,v,by rw [e]; rfl,?_,out⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · rw [e] at mem
        exact (List.mem_append.mp mem).elim (fun h => sub h) id
      · exact sub hy
    · exact ⟨[],a,w,rfl,by simp,mem⟩

variable [PartialOrder α] [DecidableLE α]

omit [DecidableEq α] [DecidableLE α] in
theorem legal_join {u v s t : List α} (h : Legal (u ++ v))
    (hs : Legal s) (ht : Legal t) (us : s.Perm u) (vt : t.Perm v) : Legal (s ++ t) :=
  legal_append.mpr ⟨hs,ht,fun x hx y hy =>
    (legal_append.mp h).2.2 x (us.subset hx) y (vt.subset hy)⟩

/-- The compression may reorder labels. Its score and exit label agree in
every left context. Neither the target nor the expanded length enters the
bound on the number of powers. -/
theorem compress (w : List α) (hw : Legal w) (q : Nat) (size : w.dedup.length ≤ q) :
    ∃ c : Code α, Narrow 2 c ∧ c.length ≤ (5*q+4)*w.dedup.length ∧
      Legal (decode c) ∧ (decode c).Perm w ∧ Same (decode c) w := by
  generalize hn : w.dedup.length = n
  induction n using Nat.strong_induction_on generalizing w with
  | h n ih =>
    by_cases empty : w = []
    · subst w; exact ⟨[],by simp [Narrow],by simp,legal_nil,.rfl,Same.refl _⟩
    obtain ⟨u,x,v,e,sub,out⟩ := first_final w empty
    subst w
    obtain ⟨_,hx,across⟩ := legal_append.mp hw
    have hu : Free u := fun a ha b hb => across b hb a (sub ha)
    have smaller := type_bound (List.subset_append_right u (x :: v))
    rw [List.dedup_cons_of_notMem out,List.length_cons,hn] at smaller
    obtain ⟨c,hc,lc,ec,sc⟩ := pack_free u hu
    obtain ⟨d,hd,ld,legal,ed,sd⟩ := ih v.dedup.length (by omega) v
      (legal_cons.mp hx).2 (by omega) rfl
    have su := type_bound (List.subset_append_left u (x :: v))
    let t : Code α := c ++ ([x],1) :: d
    refine ⟨t,narrow_append hc (narrow_cons.mpr ⟨by simp,hd⟩),?_,?_⟩
    · rw [show n = v.dedup.length + (n - v.dedup.length) by omega, Nat.mul_add]
      have lower := Nat.mul_le_mul_left (5*q+4) (show 1 ≤ n - v.dedup.length by omega)
      rw [Nat.mul_one] at lower
      simp only [t,List.length_append,List.length_cons]
      omega
    have eq : decode t = decode c ++ x :: decode d := by simp [t,copies]
    rw [eq]
    exact ⟨legal_join hw (hu.mono ec.subset).legal (legal_prepend hx ed legal)
      ec (ed.cons x),ec.append (ed.cons x), sc.join ((Same.refl [x]).join sd)⟩

theorem compact_iff (types : List α) (all : ∀ a, a ∈ types) (L : α → Nat) (t : Nat)
    [DecidableLT α] :
    (∃ w, Fits L w ∧ jumps w = t) ↔
    ∃ d : Code α, Narrow 2 d ∧ d.length ≤ (5*types.length+4)*types.length ∧
      verify types L t d = true := by
  constructor
  · rintro ⟨w,hw,sw⟩
    have sz : w.dedup.length ≤ types.length :=
      (List.nodup_dedup _).length_le_of_subset (fun a _ => all a)
    obtain ⟨c,hc,lc,legal,e,s⟩ := compress w hw.1 _ sz
    exact ⟨c,hc,lc.trans (Nat.mul_le_mul_left _ sz),(verify_iff types all L t c).mpr
      ⟨⟨legal, fun a => (e.count_eq a).trans (hw.2 a)⟩,(s.cost none).trans sw⟩⟩
  · rintro ⟨c,_,_,ok⟩
    exact ⟨decode c,(verify_iff _ all _ _ _).mp ok⟩

end CompressedJump
