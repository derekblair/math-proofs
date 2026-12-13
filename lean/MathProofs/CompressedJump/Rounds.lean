import MathProofs.CompressedJump.Layer

/-! # Packing consecutive layers without permuting any choices -/
namespace CompressedJump.Scheduler
open Batch

variable {α : Type*} {A T w : List α} {f : α → Int} {H : Int}
    {R : α → α → Prop} {ban : Bool} {p : Option α}

def Ready (R : α → α → Prop) (ban : Bool) (T : List α) (p : Option α) :=
  ∃ s r, s.Perm T ∧ Block R r s ∧ stop ban s = p

def Begins (R : α → α → Prop) (p : Option α) (T : List α) (c : Code α) :=
  ∃ u n d, u.Perm T ∧ Block R p u ∧ c = (u,n+1) :: d

theorem single (w : List α) : decode [(w,1)] = w := by simp [copies]

theorem prepend {b : Nat} {u : List α} (l : u.length ≤ b)
    {d : Code α} (h : Narrow b d) : Narrow b ((u,1) :: d) := narrow_cons.mpr ⟨l,h⟩

variable [DecidableEq α]

/-- A stable run costs one power. Each new level where the top set
strictly grows can require an exceptional round and a stable power. -/
theorem layers (anti : ∀ x y, R x y → R y x → x = y) (nd : A.Nodup)
    (walk : Walk R ban A p f w) (t : Top A f H T)
    (start : 2 ≤ T.length ∨ (ban = false ∧ p = none ∧ 1 ≤ T.length)) :
    ∃ c : Code α, decode c = w ∧ Narrow A.length c ∧
      c.length ≤ 2*(A.length-T.length)+3 ∧
      (Ready R ban T p → c.length ≤ 2*(A.length-T.length)+2) ∧
      (T.length ≤ w.length → Begins R p T c) := by
  generalize size : w.length = n
  induction n using Nat.strong_induction_on generalizing p w f T H with
  | h n ih =>
    rw [← size]
    have pos : 1 ≤ T.length := by omega
    have ok := t.nd.length_le_of_subset t.sub
    by_cases long : T.length ≤ w.length
    case neg =>
      exact ⟨[(w,1)],single w,prepend (by omega) (by simp [Narrow]),by simp,
        fun _ => by simp,fun h => (long h).elim⟩
    have free : ∃ a ∈ T, p ≠ some a := by
      rcases start with many | ⟨_,rfl,_⟩
      · exact room t.nd many p
      obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil T (by intro h; simp [h] at pos)
      exact ⟨_,hx,by simp⟩
    obtain ⟨u,v,ev,e,block,tail⟩ := extract walk t free long
    have ul := e.length_eq
    have eq := congrArg List.length ev
    rw [List.length_append] at eq
    obtain ⟨U,top,sub,grow⟩ := t.advance nd e
    have bigger := t.nd.length_le_of_subset sub
    have le := top.nd.length_le_of_subset top.sub
    have valid : 2 ≤ U.length ∨ (ban = false ∧ stop ban u = none ∧ 1 ≤ U.length) := by
      rcases start with many | ⟨rfl,_,_⟩
      · exact .inl (by omega)
      · exact .inr ⟨rfl,rfl,by omega⟩
    obtain ⟨d,ed,hd,ld,rd,bd⟩ := ih v.length (by omega) tail top valid rfl
    have add (l : d.length ≤ 2*(A.length-T.length)+2)
        (r : Ready R ban T p → d.length ≤ 2*(A.length-T.length)+1) :
        ∃ c : Code α, decode c = w ∧ Narrow A.length c ∧
          c.length ≤ 2*(A.length-T.length)+3 ∧
          (Ready R ban T p → c.length ≤ 2*(A.length-T.length)+2) ∧
          (T.length ≤ w.length → Begins R p T c) := by
      refine ⟨(u,1) :: d,?_,prepend (by omega) hd,by simp; omega,
        fun h => by have := r h; simp; omega,fun _ => ⟨u,0,d,e,block,rfl⟩⟩
      simp [copies,ed,ev]
    rcases grow with sameU | gt
    · subst U
      have short := rd ⟨u,p,e,block,rfl⟩
      by_cases m : T.length ≤ v.length
      · by_cases ready : Ready R ban T p
        · obtain ⟨s,r,es,bs,prev⟩ := ready
          obtain ⟨z,k,l,ez,bz,rfl⟩ := bd m
          subst p
          have same := stable anti (es.nodup_iff.mpr t.nd) (es.trans e.symm)
            (e.trans ez.symm) bs block bz
          subst z
          refine ⟨(u,k+2) :: l,?_,narrow_cons.mpr ⟨by omega,(narrow_cons.mp hd).2⟩,
            by omega,fun _ => short,fun _ => ⟨u,k+1,l,e,block,rfl⟩⟩
          rw [decode_cons,copies_front,List.append_assoc,← decode_cons,ed,ev]
        exact add short fun h => (ready h).elim
      refine ⟨[(u,1),(v,1)],?_,prepend (by omega) (prepend (by omega) (by simp [Narrow])),
        by simp,fun _ => by simp,fun _ => ⟨u,0,[(v,1)],e,block,rfl⟩⟩
      simp [copies,ev]
    · exact add (by omega) (fun _ => by omega)

end CompressedJump.Scheduler
