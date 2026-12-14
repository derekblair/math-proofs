import MathProofs.Kirkman27.Encode

namespace Kirkman27.Rotational

def Names (B : Nat → Prop) (s : Nat) :=
  ∀ t, B t ↔ ∃ i, Hit s i ∧ triangle i = t

theorem encodeFirst {B : Nat → Prop} (h : First B) :
    ∃ s, Names B s ∧ Cover starters s := by
  classical
  let pick (t : Nat) := if ht : B t then Classical.choose (present h ht) else 0
  have good (t : Nat) (ht : B t) : pick t < 1640 ∧ triangle (pick t) = t := by
    simpa [pick, ht] using Classical.choose_spec (present h ht)
  let P (i : Nat) := B (triangle i) ∧ pick (triangle i) = i
  let s := gather (fun i => if P i then one i else 0) 1640
  have spec (i : Nat) : Hit s i ↔ i < 1640 ∧ P i := by
    rw [hit_gather]
    constructor
    · rintro ⟨k,hk,hk'⟩
      split at hk'
      · have := hit_one.mp hk'
        subst k
        exact ⟨hk,by assumption⟩
      · simp [Hit] at hk'
    · rintro ⟨hi,pi⟩
      exact ⟨i,hi,by simp [pi]⟩
  have names : Names B s := by
    intro t
    constructor
    · intro ht
      obtain ⟨hi,e⟩ := good t ht
      exact ⟨_, (spec _).mpr ⟨hi,by simp [P,e,ht]⟩, e⟩
    · rintro ⟨i,hi,rfl⟩
      exact ((spec i).mp hi).2.1
  refine ⟨s,names,fun i hi => hit_low.mpr ((spec i).mp hi).1,?_,?_⟩
  · intro x hx
    change x < 48 at hx
    by_cases lt : x < 24
    · obtain ⟨v,hv,he⟩ := rawPoint lt
      obtain ⟨t,ht,a,ha,rfl⟩ := h.points v hv
      obtain ⟨i,hi,rfl⟩ := (names t).mp ht
      have vi := ((spec i).mp hi).1
      exact ⟨i,hi,hit_col.mpr ⟨vi,hit_mask.mpr
        ⟨a,by omega,(lookup vi ha).1.1.trans he⟩⟩⟩
    · obtain ⟨p,e⟩ := standard_spec (a := x) (by omega) (by omega)
      obtain ⟨t,ht,a,k,ha,hk,hp⟩ := h.pairs _ p (by omega)
      obtain ⟨i,hi,rfl⟩ := (names t).mp ht
      have vi := ((spec i).mp hi).1
      have he := (offset (sides (h.legal _ ht) ha)).2.2 k hk
      rw [hp,e] at he
      exact ⟨i,hi,hit_col.mpr ⟨vi,hit_mask.mpr
        ⟨3+a,by omega,(lookup vi ha).1.2.trans he.symm⟩⟩⟩
  · intro i hi j hj ne bad
    obtain ⟨x,xi,_,xj⟩ := hit_clash.mp bad
    obtain ⟨vi,bi,pi⟩ := (spec i).mp hi
    obtain ⟨vj,bj,pj⟩ := (spec j).mp hj
    apply ne
    suffices eq : triangle i = triangle j from pi.symm.trans ((congrArg pick eq).trans pj)
    rcases readRow vi xi with ⟨l,a,ha,ea⟩ | ⟨l,a,ha,ea⟩ <;>
      rcases readRow vj xj with ⟨m,b,hb,eb⟩ | ⟨m,b,hb,eb⟩
    · have u := (pointAt (lookup vi ha).2).2
      have v := (pointAt (lookup vj hb).2).2
      rw [ea] at u
      rw [eb] at v
      exact h.disjoint _ bi _ bj _ _ ha hb (u.symm.trans v)
    · omega
    · omega
    · exact (different h bi bj ha hb (ea.trans eb.symm)).1

end Kirkman27.Rotational
