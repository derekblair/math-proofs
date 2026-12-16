import Mathlib.Algebra.Order.BigOperators.Group.Finset
import MathProofs.ProjectiveNine.Routes
namespace ProjectiveNine
open Finset
variable {V W : Type} [DecidableEq V] [DecidableEq W]
  {G : V → V → Prop} {R : W → W → Prop} {U : Finset W}

/-- A point of the quotient represents either one original vertex or a
facial triangle. An edge between different fibres supplies one port in
each fibre. Two different exits of a triangle use different vertices. -/
structure Collapse (G : V → V → Prop) (R : W → W → Prop) (U : Finset W) where
  proj : V → W
  sym : ∀ {a b}, G a b → G b a
  ne : ∀ {x y}, R x y → x ≠ y
  plain : ∀ {a b}, proj a ∈ U → proj a = proj b → a = b
  connect : ∀ {x y}, R x y → ∃ a b, proj a = x ∧ proj b = y ∧ G a b
  ports : ∀ {a b p q}, proj a ∉ U → proj a = proj b → G a p → G b q →
    proj a ≠ proj p → proj a ≠ proj q → proj p ≠ proj q → a ≠ b
  triangle : ∀ {a b}, proj a ∉ U → proj a = proj b → a ≠ b →
    G a b ∧ ∃ c, proj c = proj a ∧ c ≠ a ∧ c ≠ b ∧ G a c ∧ G c b

namespace Collapse

/-- L specifies which triangles take the longer internal route. -/
def cost (U L : Finset W) (x : W) : ℕ :=
  if x ∈ U then 1 else if x ∈ L then 3 else 2

theorem cost_pos (U L : Finset W) (x : W) : 0 < cost U L x := by
  unfold cost; split_ifs <;> decide

variable (P : Collapse G R U) (L : Finset W)

/-- Prepend the chosen route in one fibre, keeping the new initial
vertex outside the set of internal vertices. -/
theorem prepend {i a b p q : V} {T : Finset V}
    (t : Trace G a b T) (ia : P.proj i = P.proj a)
    (ip : G i p) (aq : G a q) (ii : P.proj i ≠ P.proj p) (iq : P.proj i ≠ P.proj q)
    (pq : P.proj p ≠ P.proj q) (fresh : ∀ z ∈ T, P.proj z ≠ P.proj i) :
    ∃ T', Trace G i b T' ∧ i ∉ T' ∧ (∀ z ∈ T', z ∈ T ∨ P.proj z = P.proj i) ∧
      T'.card + 1 = T.card + cost U L (P.proj i) := by
  have ni : i ∉ T := fun h => fresh _ h rfl
  have na : a ∉ T := fun h => fresh _ h ia.symm
  by_cases s : P.proj i ∈ U
  · obtain rfl := P.plain s ia
    exact ⟨T,t,ni,fun _ h => Or.inl h,by simp [cost,s]⟩
  have d := P.ports s ia ip aq ii iq pq
  obtain ⟨j,c,e,ci,ca,l,r⟩ := P.triangle s ia d
  by_cases v : P.proj i ∈ L
  · have nc : c ∉ T := fun h => fresh _ h e
    refine ⟨insert c (insert a T),.step l (.step r t na) (by simp [ca,nc]),
      by simp [ci.symm,d,ni],?_,?_⟩
    · intro z h
      simp only [mem_insert] at h
      rcases h with rfl|rfl|h
      · exact .inr e
      · exact .inr ia.symm
      · exact .inl h
    · rw [card_insert_of_notMem (by simp [ca,nc]),card_insert_of_notMem na]
      simp [cost,s,v]
  · refine ⟨insert a T,.step j t na,by simp [d,ni],?_,?_⟩
    · intro z h
      exact (mem_insert.mp h).elim (fun f => .inr (f ▸ ia.symm)) Or.inl
    · simp [card_insert_of_notMem na,cost,s,v]

/-- Port information at the two ends lets the induction choose compatible
routes even when both end fibres are triangles. -/
theorem carry {x y : W} {S : Finset W} (t : Trace R x y S)
    (d : x ≠ y) (xs : x ∉ S) (ys : y ∉ S) :
    ∃ a b T, P.proj a = x ∧ P.proj b = y ∧ Trace G a b T ∧
      (∀ z ∈ T, P.proj z ∈ S) ∧ T.card = ∑ w ∈ S, cost U L w ∧
      (∃ q, G a q ∧ (P.proj q ∈ S ∨ S = ∅ ∧ P.proj q = y)) ∧ (∃ q, G b q ∧ (P.proj q ∈ S ∨ S = ∅ ∧ P.proj q = x)) := by
  induction t with
  | @edge x y xy =>
    obtain ⟨a,b,u,v,e⟩ := P.connect xy
    exact ⟨a,b,∅,u,v,.edge e,by simp,by simp,⟨b,e,by simp [v]⟩,⟨a,P.sym e,by simp [u]⟩⟩
  | @step x y z S e _ n ih =>
    simp only [mem_insert,not_or] at xs ys
    obtain ⟨i,j,fi,fj,ij⟩ := P.connect e
    obtain ⟨a,b,T,u,v,r,h,l,⟨q,aq,g⟩,w,bs,m⟩ := ih (Ne.symm ys.1) n ys.2
    have iq : P.proj i ≠ P.proj q := by rw [fi]; intro eq; rw [← eq] at g; simp [d,xs.2] at g
    have jq : P.proj j ≠ P.proj q := by
      rw [fj]; intro eq; rw [← eq] at g; simp [Ne.symm ys.1,n] at g
    obtain ⟨B,tr,nn,sub,sz⟩ := P.prepend L r (fj.trans u.symm) (P.sym ij) aq
      (by rw [fj,fi]; exact Ne.symm xs.1) jq iq
      (fun z hz eq => n ((eq.trans fj) ▸ h z hz))
    refine ⟨i,b,insert j B,fi,v,.step ij tr nn,?_,?_,⟨j,ij,by simp [fj]⟩,w,bs,?_⟩
    · intro c hc
      rcases mem_insert.mp hc with rfl|o
      · exact mem_insert.mpr (.inl fj)
      · rcases sub c o with a|a
        · exact mem_insert_of_mem (h c a)
        · exact mem_insert.mpr (.inl (a.trans fj))
    · rw [card_insert_of_notMem nn,sz,fj,l,sum_insert n,add_comm]
    · simp only [mem_insert] at ⊢; tauto

include P in
theorem lift {A : Finset W} (h : Cycle R A) :
    ∃ B, Cycle G B ∧ B.card = ∑ x ∈ A, cost U L x := by
  obtain ⟨size,x,S,xs,rfl,t⟩ := h
  cases t with
  | edge e => exact (P.ne e rfl).elim
  | @step _ y _ S e r ys =>
    have xy := P.ne e
    have xx := (not_or.mp (mt mem_insert.mpr xs)).2
    have ns : S.Nonempty := by
      rw [card_insert_of_notMem xs,card_insert_of_notMem ys] at size
      exact card_pos.mp (by omega)
    obtain ⟨i,j,ix,jy,g⟩ := P.connect e
    obtain ⟨a,b,T,ay,bx,z,sub,sz,⟨q,aq,m⟩,p,bp,n⟩ := P.carry L r xy.symm ys xx
    have qa : P.proj q ∈ S := m.resolve_right (fun t => ns.ne_empty t.1)
    have pb : P.proj p ∈ S := n.resolve_right (fun t => ns.ne_empty t.1)
    have ip : P.proj i ≠ P.proj p := fun v => xx ((v.symm.trans ix) ▸ pb)
    have jp : P.proj j ≠ P.proj p := fun v => ys ((v.symm.trans jy) ▸ pb)
    have iq : P.proj i ≠ P.proj q := fun v => xx ((v.symm.trans ix) ▸ qa)
    have jq : P.proj j ≠ P.proj q := fun v => ys ((v.symm.trans jy) ▸ qa)
    have ij : P.proj i ≠ P.proj j := by rw [ix,jy]; exact xy
    obtain ⟨C,k,jc,f,w⟩ := P.prepend L z (jy.trans ay.symm) (P.sym g) aq ij.symm jq iq
      (fun v hv eq => ys ((eq.trans jy) ▸ sub v hv))
    obtain ⟨D,t,id',l,o⟩ := P.prepend L (k.reverse P.sym) (ix.trans bx.symm) g bp ij ip jp
      (by
        intro v hv eq
        rcases f v hv with a'|a'
        · exact xx ((eq.trans ix) ▸ sub v a')
        · exact ij (eq.symm.trans a'))
    have jd : j ∉ D := by
      intro hj
      exact (l j hj).elim jc ij.symm
    have I : i ≠ j := fun h => ij (congrArg P.proj h)
    have result : (insert i (insert j D)).card =
        ∑ w ∈ insert x (insert y S), cost U L w := by
      rw [card_insert_of_notMem (by simp [I,id']),card_insert_of_notMem jd,
        sum_insert xs,sum_insert ys]
      rw [ix] at o
      rw [jy] at w
      omega
    refine ⟨_,⟨?_,i,insert j D,by simp [I,id'],rfl,t.last (P.sym g) jd⟩,result⟩
    rw [result]
    refine size.trans ?_
    simpa using (sum_le_sum (s := insert x (insert y S))
      (f := fun _ => 1) (g := cost U L) fun w _ => cost_pos U L w)

end Collapse
end ProjectiveNine
