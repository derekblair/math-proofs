import MathProofs.TomarPencil.MixedSquare
import MathProofs.TomarPencil.Collision

/-! Two rows from an off-diagonal square force the axis block of
the common marked triple. No three can be covered together, so the
targets within each such square must form a matching. -/
namespace TomarPencil
open Finset
variable {P L : Type*} [DecidableEq P] [DecidableEq L] {T : TD P L}

namespace TD.Skeleton.Selection
variable {S : T.Skeleton} {U : Finset P} {D : Finset (Finset P)} {o : P}
  (Q : S.Selection U D o) {l m n : L} {R : Finset L}

theorem forced (hr : R ∈ S.candidates) (d : 2 ≤ (Q.pickup R).card) :
    (Q.pickup R).card = 2 ∧
    ∃ t ∈ S.complete R, t ∈ S.bundle U o ∧ S.weight Q.I t = 3 := by
  obtain ⟨a,ha,t,it,u⟩ := S.one_per_column hr Q.quad.u
  obtain ⟨b,hb,r,ir,v⟩ := S.one_per_column hr Q.quad.v
  obtain ⟨c,hc,s,is,w⟩ := S.one_per_column hr Q.quad.w
  obtain ⟨e,he,k,ik,x⟩ := S.one_per_column hr Q.quad.x
  have bc := S.split_axis hr Q.quad.v Q.quad.w Q.quad.vw hb hc ir v is w
  have be := S.split_axis hr Q.quad.v Q.quad.x Q.quad.vx hb he ir v ik x
  have ce := S.split_axis hr Q.quad.w Q.quad.x Q.quad.wx hc he is w ik x
  obtain ⟨A⟩ := Q.parts.small _ Q.i
  obtain ⟨F⟩ := Q.parts.small _ Q.j
  obtain ⟨G⟩ := Q.parts.small _ Q.h
  have i := mark_sum hr A Q.quad.u ha it u
  have j := mark_sum hr A Q.quad.v hb ir v
  have h := mark_sum hr F Q.quad.w hc is w
  have y := mark_sum hr G Q.quad.x he ik x
  have first := (Q.lines _ Q.i _ Q.quad.u).mod_three A Q.quad.u ha u
  have second := (Q.lines _ Q.i _ Q.quad.v).mod_three A Q.quad.v hb v
  have third := (Q.lines _ Q.j _ Q.quad.w).mod_three F Q.quad.w hc w
  have fourth := (Q.lines _ Q.h _ Q.quad.x).mod_three G Q.quad.x he x
  have minimum : 2 ≤ cost o b + cost o c + cost o e := by
    unfold cost
    split_ifs <;> grind
  have total := Q.payoff hr
  simp only [weight3,sum_add_distrib] at total
  have full : S.weight Q.I t = 3 := by
    have le := cost_le o a
    omega
  refine ⟨by omega,t,it,?_,full⟩
  by_cases z : o = a
  · rwa [z]
  rw [cost,ite_eq_right z] at first
  omega

theorem linked {t : L} (g : t ∈ S.bundle U o) (a : S.weight Q.I t = 3)
    (kl : Q.inSquare l) (km : Q.inSquare m)
    (hr : R ∈ S.candidates) (p : (l,m) ∈ TD.pairsOf (S.complete R)) :
    (l,t) ∈ TD.pairsOf (S.complete R) ∧ (Q.pickup R).card = 2 := by
  obtain ⟨i,j,ne⟩ := TD.pair_iff.mp p
  have vl := Q.picks (complete_row i kl.1) kl
  have vm := Q.picks (complete_row j km.1) km
  obtain ⟨sz,r,w,b,c⟩ := Q.forced hr (one_lt_card.mpr ⟨_,vl,_,vm,ne⟩)
  obtain ⟨A⟩ := Q.parts.small _ Q.i
  have axis := (Q.lines _ Q.i _ Q.quad.u).1
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (U ∩ Q.I).card by
    rw [A.three _ (mem_erase.mp Q.quad.u).2 (mem_erase.mp Q.quad.u).1]; decide)
  have eq := (S.through Q.quad.u axis (mem_inter.mp hz).1).unique
    ⟨b,(full_iff A Q.quad.u axis b).mp c hz⟩ ⟨g,(full_iff A Q.quad.u axis g).mp a hz⟩
  subst r
  exact ⟨TD.pair_iff.mpr ⟨i,w,fun e => (S.in_bundle Q.quad.u axis g).2.1 (e ▸ kl.1)⟩,sz⟩

def Matching : Prop :=
  ∀ l m n, Q.inSquare l → Q.inSquare m → Q.inSquare n →
    (l,m) ∈ S.targets → (l,n) ∈ S.targets → m = n

theorem matching (h : ¬ S.Rejected) : Q.Matching := by
  classical
  intro l m n kl km kn lm ln
  obtain ⟨_,t,g,a⟩ := Q.lines _ Q.i _ Q.quad.u
  let pivot : ExactCover.Pivot (L × L) := fun _ v => ⟨v.choose,v.choose_spec⟩
  have solution : (S.search pivot).Nonempty :=
    nonempty_iff_ne_empty.mpr (fun e => h ⟨pivot,e⟩)
  have claims (m) (w : Q.inSquare m) :
      ∀ E ∈ S.pool, (l,m) ∈ E → (l,t) ∈ E := by
    intro E k j
    obtain ⟨R,r,rfl⟩ := mem_image.mp k
    exact (Q.linked g a kl w r j).1
  obtain ⟨E,i,p,q⟩ := ExactCover.forced_pair solution lm ln (claims _ km) (claims _ kn)
  obtain ⟨R,r,rfl⟩ := mem_image.mp i
  have sz := (Q.linked g a kl km r p).2
  obtain ⟨u,v,b⟩ := TD.pair_iff.mp p
  obtain ⟨_,w,c⟩ := TD.pair_iff.mp q
  by_contra e
  have sub : ({l,m,n} : Finset L) ⊆ Q.pickup R :=
    insert_subset (Q.picks (complete_row u kl.1) kl)
      (insert_subset (Q.picks (complete_row v km.1) km)
        (singleton_subset_iff.mpr (Q.picks (complete_row w kn.1) kn)))
  have d := card_le_card sub
  simp [sz,b,c,e] at d

end TD.Skeleton.Selection

/-- Only arrays satisfying the off-diagonal matching test remain. -/
def MatchingCases (P L : Type*) [DecidableEq P] [DecidableEq L] : Prop :=
  ∀ T : TD P L, ∀ S : T.Skeleton, S.Regular → ∀ U D,
    T.Pieces S.extra U D → T.Squares S.extra U D → ∀ o ∈ S.axisPts,
      (∀ Y ∈ D, ∀ V ∈ S.cols, S.Straight Y V o) →
      (∀ Q : S.Selection U D o, Q.Matching) → S.Rejected

theorem parallel_of_matching (h : MatchingCases P L) : ParallelCases P L := by
  intro T S reg U D pieces squares o a lines
  by_contra n
  exact n (h T S reg U D pieces squares o a lines (fun Q => Q.matching n))

end TomarPencil
