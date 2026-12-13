import MathProofs.CompressedJump.Events

/-! # Bounding the literal work after a batch hits a terminal guard -/
namespace CompressedJump.Scheduler.Bulk
open Batch
variable {α : Type*} [DecidableEq α] {A T w : List α} {f r : α → Int}
    {H : Int} {R : α → α → Prop} {d : α} {p : Option α}

theorem tied_short (walk : Walk R true A p f w) (top : Top A f H T) (many : 2 ≤ T.length)
    (left : Leaves A r w) (lastCopy : ∃ a ∈ T, r a = 1) : w.length < T.length := by
  by_contra! long
  obtain ⟨u,v,rfl,e,_⟩ := extract walk top (room top.nd many p) long
  obtain ⟨a,m,eq⟩ := lastCopy
  have pos := left a (top.sub m)
  rw [spend,List.count_append,e.count_eq,top.nd.count_of_mem m,eq] at pos
  omega

def Near (d : α) (f r : α → Int) (H : Int) (T : List α) :=
  (∃ a ∈ T, r a = 1) ∨ r d ≤ T.length ∨ f d - H ≤ T.length

def Ends (A : List α) (f : α → Int) (p : Option α) (R : α → α → Prop)
    (w : List α) (m : Nat) :=
  ∃ u v, w = u ++ v ∧ u.length ≤ 2*m ∧
    (v = [] ∨ ∃ h U, Top A (spend f u) h U ∧ 2 ≤ U.length ∧
      Walk R true A (last p u) (spend f u) v)

theorem runner_hit (away : d ∉ A) (top : Top A f H T) (ne : 0 < T.length)
    {a : α} (pick : Pick R (d :: A) (some d) (spend f [d]) a) :
    a ∈ T := by
  have da : d ≠ a := fun e => pick.2.1 (by rw [e])
  have ma := (List.mem_cons.mp pick.1).resolve_left (Ne.symm da)
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil T (List.ne_nil_of_length_pos ne)
  obtain ⟨mx,e⟩ := (top.mem _).mp hx
  have dx : d ≠ x := fun eq => away (eq.symm ▸ mx)
  have cmp := pick.2.2 x (List.mem_cons_of_mem _ mx) (by simp [dx])
  rw [use_one,use_one,ite_eq_right da,ite_eq_right dx] at cmp
  have := top.bound a ma
  exact (top.mem a).mpr ⟨ma,by omega⟩

theorem peel {a : α} (away : d ∉ A) (top : Top A f H T) (ma : a ∈ T)
    (near : Near d f r H T) (live : 0 < spend r [d,a] a) :
    Top A (spend f [d,a]) H (T.erase a) ∧ Near d (spend f [d,a]) (spend r [d,a]) H (T.erase a) := by
  have unchanged (b) (mb : b ∈ A) : spend f [d,a] b = spend f [a] b := by
    have db : d ≠ b := fun e => away (e.symm ▸ mb)
    simp [spend,db]
  have t := top.pop ma
  refine ⟨⟨t.nd,?_,fun b mb => by rw [unchanged b mb];exact t.bound _ mb⟩,?_⟩
  · intro b;rw [t.mem];exact and_congr_right (fun mb => by rw [unchanged b mb])
  have da : d ≠ a := fun e => away (e.symm ▸ top.sub ma)
  have len := List.length_erase_of_mem ma
  have pos := List.length_pos_of_mem ma
  rcases near with ⟨x,mx,e⟩ | l | l
  · have xa : x ≠ a := by
      intro eq
      subst x
      simp [spend,e,da] at live
    have dx : d ≠ x := fun e => away (e.symm ▸ top.sub mx)
    exact .inl ⟨x,(List.mem_erase_of_ne xa).mpr mx,by simp [spend,dx,Ne.symm xa,e]⟩
  · right;left;simp [spend,Ne.symm da];omega
  · right;right;simp [spend,Ne.symm da];omega

/-- With m top competitors, at most 2m additional steps before the
end of the nonexhausting prefix or entry into the tied regime. -/
theorem dominant_short (nd : (d :: A).Nodup) (dom : Dominates (d :: A) f d)
    (free : p ≠ some d) (top : Top A f H T) (ne : 0 < T.length)
    (near : Near d f r H T) (left : Leaves (d :: A) r w)
    (walk : Walk R true (d :: A) p f w) : Ends (d :: A) f p R w T.length := by
  generalize l : w.length = n
  induction n using Nat.strong_induction_on generalizing w f p r T with
  | h n ih =>
    by_cases short : w.length ≤ 2*T.length
    · exact ⟨w,[],by simp,short,.inl rfl⟩
    obtain ⟨y,a,v,rfl⟩ : ∃ y a v, w = y :: a :: v := by
      cases w with
      | nil => simp at short
      | cons y w => cases w <;> simp_all only [List.length_cons,List.length_nil] <;>
        first | omega | exact ⟨_,_,_,rfl⟩
    rw [Walk] at walk
    have e := dom.forced walk.1 free
    subst y
    rcases dom.next nd with keep | ⟨h,U,t,m⟩
    · rw [Walk] at walk
      have away := (List.nodup_cons.mp nd).1
      have ma := runner_hit away top ne walk.2.1
      have da : d ≠ a := fun e => away (e.symm ▸ top.sub ma)
      have stock (x) (mx : x ∈ d :: A) : 0 < spend r [d,a] x := by
        have := left _ mx
        rw [show d :: a :: v = [d,a] ++ v by rfl,spend_append,spend] at this
        omega
      obtain ⟨t,bound⟩ := peel away top ma near (stock a (List.mem_cons_of_mem _ (top.sub ma)))
      have act : Dominates (d :: A) (spend f [d,a]) d := by
        rw [show [d,a] = [d] ++ [a] by rfl,spend_append]
        exact keep.other (Ne.symm da)
      have len := List.length_erase_of_mem ma
      have more : 0 < (T.erase a).length := by
        by_contra! z
        have empty := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero z)
        have high : H < spend f [d] d := by
          have lt := keep.2 _ (List.mem_cons_of_mem _ (top.sub ma)) (Ne.symm da)
          rwa [use_one,ite_eq_right da,((top.mem _).mp ma).2] at lt
        have := stock d (by simp)
        simp [Near,empty,spend,Ne.symm da] at bound this
        rw [use_one,ite_eq_left rfl] at high
        omega
      have tail : Walk R true (d :: A) (some a) (spend f [d,a]) v := by
        rw [show [d,a] = [d] ++ [a] by rfl,spend_append]
        exact walk.2.2
      have rem : Leaves (d :: A) (spend r [d,a]) v := by
        intro b mb; rw [← spend_append]; exact left b mb
      obtain ⟨u,z,eq,m,fin⟩ := ih v.length (by simp at l;omega) act (by simp [Ne.symm da])
        t more bound rem tail rfl
      refine ⟨[d,a] ++ u,z,by rw [eq];rfl,by simp;omega,?_⟩
      rw [last_append,spend_append];exact fin
    · exact ⟨[d],a :: v,rfl,by simp;omega,.inr ⟨h,U,t,m,walk.2⟩⟩

end CompressedJump.Scheduler.Bulk
