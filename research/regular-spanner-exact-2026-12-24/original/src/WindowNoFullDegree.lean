import DivisibleExact
open Finset Classical GraphClassRows WindowStructure
namespace ShapeReduction
variable {n:ℕ}
theorem window_no_full_degree_lower (A:Fin n→Fin n→Bool) (Q:Fin n→Fin n→Prop) {k r:ℕ}
    (hk:5≤k) (hr:3≤r) (hn:n=k+1+r)
    (hs:∀ x y,A x y=A y x) (hl:∀ x,A x x=false)
    (hAQ:∀ x y,A x y=true→Q x y) (hQsym:∀ x y,Q x y↔Q y x)
    (hQdeg:∀ x,(univ.filter (Q x)).card=k)
    (hQloop:∀ x,¬Q x x) (hcover:∀ x y,Q x y→stripNear A univ x y)
    (hconn:∀ a b,Relation.ReflTransGen (fun a b=>edgeLabel a b∈edgeSet A) a b)
    (hdeg:∀ x,GraphClassRows.d A x<k) :
    2*k-8≤2*((edgeSet A).card-n) := by
  have hS:supportSet A=∅:=by
    apply eq_empty_iff_forall_notMem.mpr
    intro s h
    have he:GraphClassRows.d A s=k:=(support_saturation A Q hs hl hAQ hQdeg hQloop hcover h).2
    exact (Nat.ne_of_lt (hdeg s)) he
  have hL:leafSet A=∅:=by
    apply eq_empty_iff_forall_notMem.mpr
    intro l hl'
    obtain ⟨y,hy⟩:=leaf_unique A hl'
    have hh:y∈supportSet A:=mem_filter.mpr ⟨mem_univ _,l,hl',(hy y).mpr rfl⟩
    simp [hS] at hh
  let W:=coreW A
  have hW:W=univ:=by simp [W,coreW,coreSet,hS,hL]
  let I:Type:={x:Fin n // x∈supportSet A}
  have hI:IsEmpty I:=⟨fun x=>by have h:=x.property; simp [hS] at h⟩
  let Z:=fun i:I=>W.filter (fun v=>A v i.val=true)
  let f:=fun x:Fin n=>(univ.filter (fun i:I=>x∈Z i)).card
  let U:=W.filter (fun x=>f x=0)
  let D:=W.filter (fun x=>f x=2)
  have hf:∀ x,f x=0:=by intro x; simp [f]
  have hU:U.card=k+1+r:=by simp [U,hf,hW,hn]
  have hD:D=∅:=by simp [D,hf]
  have hsmall:∀ x∈W,f x≤2:=by simp [hf]
  have h:=original_large_U_bound A Q hk (by decide : 2≤2) (by omega : 1≤r) (by omega : k+1<n)
    hs hl hAQ hQsym hQdeg hQloop hcover hconn
  change U.card=k+1+r→(∀ x∈W,f x≤2)→D=∅→
    2*k-8≤2*((edgeSet A).card-n) ∨ (r=1∧2*k-10≤2*((edgeSet A).card-n)) ∨ k≤2+((edgeSet A).card-n) at h
  rcases h hU hsmall hD with h|⟨h,_⟩|h <;> omega
#print axioms window_no_full_degree_lower
end ShapeReduction
