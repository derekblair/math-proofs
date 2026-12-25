import TwoFactorAdjacent
open scoped BigOperators
namespace SeedTree
open Finset
variable {V:Type*}
theorem unique_closer_neighbor (G:SimpleGraph V) (hT:G.IsTree) (x c p q:V)
    (hp:G.Adj p c) (hq:G.Adj q c)
    (hpD:G.dist x p+1=G.dist x c) (hqD:G.dist x q+1=G.dist x c) : p=q := by
  obtain ⟨P,hP⟩:=hT.connected.exists_walk_length_eq_dist x p
  obtain ⟨Q,hQ⟩:=hT.connected.exists_walk_length_eq_dist x q
  have hPL:(P.concat hp).length=G.dist x c:=by rw [SimpleGraph.Walk.length_concat,hP,hpD]
  have hQL:(Q.concat hq).length=G.dist x c:=by rw [SimpleGraph.Walk.length_concat,hQ,hqD]
  have heq:=Subtype.mk.inj (hT.isAcyclic.subsingleton_path x c |>.elim
      ⟨P.concat hp,(P.concat hp).isPath_of_length_eq_dist hPL⟩ ⟨Q.concat hq,(Q.concat hq).isPath_of_length_eq_dist hQL⟩)
  have hh:=congrArg SimpleGraph.Walk.penultimate heq
  simpa only [SimpleGraph.Walk.penultimate_concat] using hh
theorem radius_two_midpoint (G:SimpleGraph V) (hT:G.IsTree) (p q c x:V) (hpq:p≠q)
    (hp:G.Adj p c) (hq:G.Adj q c) (hpx:G.dist x p≤2) (hqx:G.dist x q≤2) :
    G.dist x c≤1 := by
  have hpD:=hT.dist_eq_dist_add_one_of_adj x hp
  have hqD:=hT.dist_eq_dist_add_one_of_adj x hq
  by_contra! h
  have h1:G.dist x p+1=G.dist x c:=by omega
  have h2:G.dist x q+1=G.dist x c:=by omega
  exact hpq (unique_closer_neighbor G hT x c p q hp hq h1 h2)
theorem tree_dist_parity_walk (G:SimpleGraph V) (hT:G.IsTree) (x:V) {u v:V} (P:G.Walk u v) :
    (G.dist x u+P.length)%2=G.dist x v%2 := by
  induction P with
  | nil => simp
  | @cons u w v h P ih =>
    have hstep:=hT.dist_eq_dist_add_one_of_adj x h
    simp only [SimpleGraph.Walk.length_cons]
    omega
theorem radius_two_far_support (G:SimpleGraph V) (hT:G.IsTree) {p q:V}
    (hd:3≤G.dist p q) (P:G.Walk p q) (hP:P.length=G.dist p q)
    (x:V) (hpx:G.dist p x≤2) (hxq:G.dist x q≤2) :
    x∈P.support := by
  have htri:=hT.connected.dist_triangle (u:=p) (v:=x) (w:=q)
  have hp:=tree_dist_parity_walk G hT x P
  rw [hP,SimpleGraph.dist_comm (u:=x) (v:=p)] at hp
  have heq:G.dist p x+G.dist x q=G.dist p q:=by omega
  obtain ⟨A,hA⟩:=hT.connected.exists_walk_length_eq_dist p x
  obtain ⟨B,hB⟩:=hT.connected.exists_walk_length_eq_dist x q
  have hAB:(A.append B).length=G.dist p q:=by rw [SimpleGraph.Walk.length_append,hA,hB,heq]
  have he:=Subtype.mk.inj (hT.isAcyclic.subsingleton_path p q |>.elim
      ⟨A.append B,(A.append B).isPath_of_length_eq_dist hAB⟩ ⟨P,P.isPath_of_length_eq_dist hP⟩)
  rw [←he]
  exact SimpleGraph.Walk.support_subset_support_append_left _ _ A.end_mem_support
#print axioms unique_closer_neighbor
#print axioms radius_two_midpoint
#print axioms radius_two_far_support
end SeedTree
