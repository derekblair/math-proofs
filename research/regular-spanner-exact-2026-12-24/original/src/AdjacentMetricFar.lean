import CrossWingFar
namespace SeedTree
open Finset
variable {V:Type*}
theorem adjacent_root_opposite_neighbors_far (T:SimpleGraph V) (hT:T.IsTree) (p q u v:V)
 (hpq:T.Adj p q) (hu:T.Adj p u) (hv:T.Adj q v) (huq:u≠q) (hvp:v≠p) :
 T.dist u v=3 := by
  have hp:T.dist p u=1:=SimpleGraph.dist_eq_one_iff_adj.mpr hu
  have hq:T.dist q v=1:=SimpleGraph.dist_eq_one_iff_adj.mpr hv
  have hpqD:T.dist p q=1:=SimpleGraph.dist_eq_one_iff_adj.mpr hpq
  have hpu:T.dist q p=1:=SimpleGraph.dist_eq_one_iff_adj.mpr hpq.symm
  have hdu:=hT.dist_eq_dist_add_one_of_adj q hu
  have hdv:=hT.dist_eq_dist_add_one_of_adj p hv
  have hu2:T.dist q u=2:=by have h:=hT.connected.pos_dist_of_ne huq.symm; omega
  have hv2:T.dist p v=2:=by have h:=hT.connected.pos_dist_of_ne hvp.symm; omega
  have hstep:=hT.connected.dist_triangle (u:=u) (v:=q) (w:=v)
  rw [SimpleGraph.dist_comm (u:=u) (v:=q)] at hstep
  have huvpos:0<T.dist u v:=by
    apply hT.connected.pos_dist_of_ne
    intro h
    rw [h,hq] at hu2
    omega
  obtain ⟨P,hP⟩:=hT.connected.exists_walk_length_eq_dist u v
  have hpar:=tree_dist_parity_walk T hT p P
  rw [hP,hp,hv2] at hpar
  have hnot:T.dist u v≠1:=by
    intro h
    have hUV:=SimpleGraph.dist_eq_one_iff_adj.mp h
    have hEq:=unique_closer_neighbor T hT p v u q hUV hv (by omega) (by omega)
    exact huq hEq
  omega
theorem adjacent_root_outer_far (T:SimpleGraph V) (hT:T.IsTree) (p q u v x y:V)
 (hpq:T.Adj p q) (hu:T.Adj p u) (hv:T.Adj q v)
 (hux:T.Adj u x) (hvy:T.Adj v y) (huq:u≠q) (hvp:v≠p)
 (hxP:T.dist p x=2) (hxQ:T.dist q x=3) (hyP:T.dist p y=3) :
 2<T.dist x y ∧ 2<T.dist u y ∧ 2<T.dist v x := by
  have hUD:T.dist p u=1:=SimpleGraph.dist_eq_one_iff_adj.mpr hu
  have hVD:T.dist q v=1:=SimpleGraph.dist_eq_one_iff_adj.mpr hv
  have hPQ:T.dist p q=1:=SimpleGraph.dist_eq_one_iff_adj.mpr hpq
  have hQP:T.dist q p=1:=SimpleGraph.dist_eq_one_iff_adj.mpr hpq.symm
  have huQ:T.dist q u=2:=by
    have hd:=hT.dist_eq_dist_add_one_of_adj q hu
    have hp:=hT.connected.pos_dist_of_ne huq.symm
    omega
  have hvP:T.dist p v=2:=by
    have hd:=hT.dist_eq_dist_add_one_of_adj p hv
    have hp:=hT.connected.pos_dist_of_ne hvp.symm
    omega
  have hUV:T.dist u v=3:=adjacent_root_opposite_neighbors_far T hT p q u v hpq hu hv huq hvp
  have hxy:2<T.dist x y:=by
    have hpos:=hT.connected.pos_dist_of_ne (show x≠y from fun h=>by rw [h,hyP] at hxP; omega)
    obtain ⟨P,hP⟩:=hT.connected.exists_walk_length_eq_dist x y
    have hpar:=tree_dist_parity_walk T hT p P
    rw [hP,hxP,hyP] at hpar
    by_contra! h
    have hd:T.dist x y=1:=by omega
    have hxy:=SimpleGraph.dist_eq_one_iff_adj.mp hd
    have hEq:=unique_closer_neighbor T hT p y x v hxy hvy (by omega) (by omega)
    rw [hEq,hVD] at hxQ
    omega
  have huy:2<T.dist u y:=by
    have htri:=hT.connected.dist_triangle (u:=p) (v:=u) (w:=y)
    by_contra! h
    have hd:T.dist u y=2:=by omega
    have hed:T.edist u y=2:=by rw [←(hT.connected u y).coe_dist_eq_edist,hd]; rfl
    obtain ⟨z,hz⟩:=(SimpleGraph.edist_eq_two_iff.mp hed).2.2
    have hzD1:=hT.dist_eq_dist_add_one_of_adj p hz.1
    have hzD2:=hT.dist_eq_dist_add_one_of_adj p hz.2
    have hzD:T.dist p z=2:=by omega
    have hEq:=unique_closer_neighbor T hT p y z v hz.2.symm hvy (by omega) (by omega)
    have hzz:T.Adj u z:=hz.1
    have huv:=SimpleGraph.dist_eq_one_iff_adj.mpr (show T.Adj u v by simpa only [hEq] using hzz)
    omega
  have hvx:2<T.dist v x:=by
    have htri:=hT.connected.dist_triangle (u:=q) (v:=v) (w:=x)
    by_contra! h
    have hd:T.dist v x=2:=by omega
    have hed:T.edist v x=2:=by rw [←(hT.connected v x).coe_dist_eq_edist,hd]; rfl
    obtain ⟨z,hz⟩:=(SimpleGraph.edist_eq_two_iff.mp hed).2.2
    have hzD1:=hT.dist_eq_dist_add_one_of_adj q hz.1
    have hzD2:=hT.dist_eq_dist_add_one_of_adj q hz.2
    have hzD:T.dist q z=2:=by omega
    have hEq:=unique_closer_neighbor T hT q x z u hz.2.symm hux (by omega) (by omega)
    have hzz:T.Adj v z:=hz.1
    have hvu:=SimpleGraph.dist_eq_one_iff_adj.mpr (show T.Adj v u by simpa only [hEq] using hzz)
    rw [SimpleGraph.dist_comm] at hvu
    omega
  exact ⟨hxy,huy,hvx⟩
#print axioms adjacent_root_opposite_neighbors_far
#print axioms adjacent_root_outer_far
end SeedTree
