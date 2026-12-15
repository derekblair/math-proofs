import MathProofs.CompressedJump.Rounds

/-! # Alternation with a unique leader

Until the first tie the leader alternates with a walk on the remaining
types that has no blocked choices. Each power in that walk lifts to
one power by interleaving the leader.
-/
namespace CompressedJump.Scheduler
open Batch
variable {α : Type*} {A T w : List α} {f : α → Int} {H : Int}
    {R : α → α → Prop} {ban : Bool} {p : Option α} {d : α}

theorem peak (nd : A.Nodup) (ne : A ≠ []) (f : α → Int) :
    ∃ H T, Top A f H T ∧ 1 ≤ T.length := by
  have ex (s : List α) (ns : s ≠ []) : ∃ a ∈ s, ∀ b ∈ s, f b ≤ f a := by
    induction s with
    | nil => contradiction
    | cons a s ih =>
      by_cases h : s = []
      · subst s; exact ⟨a,by simp,by simp⟩
      obtain ⟨b,hb,m⟩ := ih h
      by_cases ab : f a ≤ f b
      · exact ⟨b,by simp [hb],fun c hc => (List.mem_cons.mp hc).elim
          (fun e => e.symm ▸ ab) (m c)⟩
      refine ⟨a,by simp,fun c hc => ?_⟩
      rcases List.mem_cons.mp hc with rfl | hc
      · exact le_rfl
      · exact (m c hc).trans (le_of_not_ge ab)
  obtain ⟨a,ha,m⟩ := ex A ne
  let T := A.filter (fun b => decide (f b = f a))
  have t : Top A f (f a) T := ⟨nd.filter _,by simp [T],m⟩
  exact ⟨_,_,t,List.length_pos_of_mem ((t.mem _).mpr ⟨ha,rfl⟩)⟩

def weave (d : α) (u : List α) := u.flatMap fun a => [d,a]

theorem weave_length (d : α) (w : List α) : (weave d w).length = 2*w.length := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change (d :: a :: weave d w).length = _
    simp only [List.length_cons]; omega

theorem weave_copies (d : α) (w : List α) (n : Nat) :
    weave d (copies w n) = copies (weave d w) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [copies,copies,show ∀ a b, weave d (a ++ b) = weave d a ++ weave d b
      from fun _ _ => List.flatMap_append,ih]

def interleave (d : α) (c : Code α) : Code α := c.map fun b => (weave d b.1,b.2)

theorem weave_code (d : α) (c : Code α) {b : Nat} (h : Narrow b c) :
    decode (interleave d c) = weave d (decode c) ∧
    Narrow (2*b) (interleave d c) ∧ (interleave d c).length = c.length := by
  refine ⟨?_,?_,List.length_map _⟩
  · induction c with
    | nil => rfl
    | cons g c ih =>
      obtain ⟨u,n⟩ := g
      change decode ((weave d u,n) :: interleave d c) = _
      rw [decode_cons,ih (narrow_cons.mp h).2,decode_cons,← weave_copies]
      exact List.flatMap_append.symm
  · intro z hz
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hz
    exact (weave_length _ _).le.trans (Nat.mul_le_mul_left _ (h u hu))

variable [DecidableEq α]

theorem Walk.congr (h : Walk R ban A p f w) (g : α → Int) (eq : ∀ a ∈ A, f a = g a) :
    Walk R ban A p g w := by
  induction w generalizing p f g with
  | nil => trivial
  | cons x w ih =>
    rw [Walk] at h ⊢
    refine ⟨⟨h.1.1,h.1.2.1,fun y hy py => ?_⟩, ih h.2 _ ?_⟩
    · rw [← eq y hy,← eq x h.1.1]; exact h.1.2.2 _ hy py
    · intro a ha; simp [spend,eq a ha]

def Dominates (A : List α) (f : α → Int) (d : α) :=
  d ∈ A ∧ ∀ a ∈ A, a ≠ d → f a < f d

omit [DecidableEq α] in
theorem Dominates.forced (dom : Dominates A f d) {x : α}
    (pick : Pick R A p f x) (free : p ≠ some d) : x = d := by
  by_contra ne
  have := dom.2 x pick.1 ne
  have := pick.2.2 _ dom.1 free
  omega

theorem Dominates.other (dom : Dominates A f d) {x : α} (ne : x ≠ d) :
    Dominates A (spend f [x]) d := by
  refine ⟨dom.1,fun a ha ad => ?_⟩
  have := dom.2 _ ha ad
  rw [use_one,use_one,ite_eq_right ne]; split <;> omega

theorem Dominates.next (dom : Dominates A f d) (nd : A.Nodup) :
    Dominates A (spend f [d]) d ∨
      ∃ H T, Top A (spend f [d]) H T ∧ 2 ≤ T.length := by
  let g := spend f [d]
  have top : ∀ a ∈ A, g a ≤ g d := by
    intro a ma
    by_cases e : a = d
    · subst a; exact le_rfl
    have := dom.2 a ma e
    simp only [g,use_one,ite_eq_left,ite_eq_right (Ne.symm e)]
    omega
  by_cases ds : ∀ a ∈ A, a ≠ d → g a < g d
  · exact .inl ⟨dom.1,ds⟩
  push Not at ds
  obtain ⟨a,ma,ad,h⟩ := ds
  let T := A.filter (fun x => decide (g x = g d))
  have t : Top A g (g d) T := ⟨nd.filter _,by simp [T],top⟩
  have l : [a,d].Nodup := by simp [ad]
  refine .inr ⟨_,_,t,l.length_le_of_subset ?_⟩
  intro x m
  rcases List.mem_cons.mp m with rfl | m
  · exact (t.mem _).mpr ⟨ma,le_antisymm (top _ ma) h⟩
  · have : x = d := by simpa using m
    subst x; exact (t.mem _).mpr ⟨dom.1,rfl⟩

/-- Cut exactly on the dominant pick where equality first occurs.
If the phase ends earlier, retain the partial block. -/
theorem split_leader (anti : ∀ x y, R x y → R y x → x = y) (nd : A.Nodup)
    (walk : Walk R true A p f w) (dom : Dominates A f d) (free : p ≠ some d) :
    ∃ (u : List α) (c : Code α), w = weave d u ++ decode c ∧
      Walk R false (A.erase d) none f u ∧ Narrow A.length c ∧ c.length ≤ 2*A.length+4 := by
  generalize size : w.length = n
  induction n using Nat.strong_induction_on generalizing w f p with
  | h n ih =>
    have one := List.length_pos_of_mem dom.1
    cases w with
    | nil => exact ⟨[],[],rfl,trivial,by simp [Narrow],by simp⟩
    | cons x w =>
      rw [Walk] at walk
      have e := dom.forced walk.1 free
      subst x
      rcases dom.next nd with keep | ⟨H,T,top,many⟩
      · cases w with
        | nil => exact ⟨[],[([d],1)],rfl,trivial,prepend one (by simp [Narrow]),by simp⟩
        | cons a w =>
          obtain ⟨_,step⟩ := walk
          rw [Walk] at step
          obtain ⟨⟨ma,ne,best⟩,tail⟩ := step
          have ad : a ≠ d := fun eq => ne (by subst a; rfl)
          simp only [List.length_cons] at size
          obtain ⟨u,c,eq,gu,hc,lc⟩ := ih w.length (by omega) tail (keep.other ad)
            (by simp [after,ad]) rfl
          refine ⟨a :: u,c,?_,?_,hc,lc⟩
          · rw [eq]; rfl
          rw [Walk]
          have away (b) (hb : b ∈ A.erase d) : d ≠ b :=
            fun h => nd.not_mem_erase (a := d) (h.symm ▸ hb)
          refine ⟨⟨(List.mem_erase_of_ne ad).mpr ma,by simp,fun b hb _ => ?_⟩,gu.congr _ ?_⟩
          · have cmp := best b (List.mem_of_mem_erase hb) (by simp [after,away b hb])
            simpa only [use_one,ite_eq_right (away b hb),ite_eq_right (Ne.symm ad)] using cmp
          · intro b hb
            simp only [spend]
            simp [away b hb]
      · obtain ⟨c,eq,nc,lc,_⟩ := layers anti nd walk.2 top (.inl many)
        exact ⟨[],([d],1)::c,by simp [copies,eq,weave],trivial,prepend one nc,
          by rw [List.length_cons]; omega⟩


omit [DecidableEq α] in
theorem widen {b c : Nat} {z : Code α} (h : Narrow b z) (le : b ≤ c) :
    Narrow c z := fun f m => (h f m).trans le

theorem leader_pack (anti : ∀ x y, R x y → R y x → x = y) (nd : A.Nodup)
    (many : 2 ≤ A.length) (walk : Walk R true A p f w) (dom : Dominates A f d)
    (free : p ≠ some d) :
    ∃ c : Code α, decode c = w ∧ Narrow (2*A.length) c ∧ c.length ≤ 4*A.length+7 := by
  obtain ⟨u,c,e,gu,hc,lc⟩ := split_leader anti nd walk dom free
  have sz := List.length_erase_of_mem dom.1
  have ne : A.erase d ≠ [] := by intro h; rw [h,List.length_nil] at sz; omega
  obtain ⟨H,T,t,m⟩ := peak (nd.erase d) ne f
  obtain ⟨s,es,hs,ls,_⟩ := layers anti (nd.erase d) gu t (.inr ⟨rfl,rfl,m⟩)
  obtain ⟨ed,hd,ld⟩ := weave_code d s hs
  refine ⟨interleave d s ++ c,?_,narrow_append (widen hd (by omega))
    (widen hc (by omega)),?_⟩
  · rw [decode_append,ed,es,e]
  · rw [List.length_append,ld]; omega

theorem pack_walk (anti : ∀ x y, R x y → R y x → x = y) (nd : A.Nodup)
    (many : 2 ≤ A.length) (walk : Walk R true A p f w) :
    ∃ c : Code α, decode c = w ∧ Narrow (2*A.length) c ∧ c.length ≤ 4*A.length+8 := by
  obtain ⟨H,T,t,m⟩ := peak nd (by intro h; simp [h] at many) f
  by_cases two : 2 ≤ T.length
  · obtain ⟨s,e,h,l,_⟩ := layers anti nd walk t (.inl two)
    exact ⟨s,e,widen h (by omega),by omega⟩
  obtain ⟨d,et⟩ : ∃ d, T = [d] := List.length_eq_one_iff.mp (by omega)
  subst T
  obtain ⟨md,eq⟩ := (t.mem d).mp (by simp)
  have dom : Dominates A f d := by
    refine ⟨md,fun a ma ad => ?_⟩
    have ha := t.bound a ma
    have ne : f a ≠ H := fun h => ad (by simpa using (t.mem a).mpr ⟨ma,h⟩)
    omega
  by_cases blocked : p = some d
  · subst p
    cases w with
    | nil => exact ⟨[],rfl,by simp [Narrow],by simp⟩
    | cons x w =>
      rw [Walk] at walk
      have ne : x ≠ d := fun e => walk.1.2.1 (by rw [e])
      obtain ⟨c,e,h,l⟩ := leader_pack anti nd many walk.2 (dom.other ne) (by simp [after,ne])
      exact ⟨([x],1)::c,by simp [copies,e],prepend (by simp; omega) h,by simp; omega⟩
  obtain ⟨c,e,h,l⟩ := leader_pack anti nd many walk dom blocked
  exact ⟨c,e,h,by omega⟩

end CompressedJump.Scheduler
