import MidCommonOne
namespace SeedTwoHub
open Finset
variable {V:Type*} [Fintype V] [DecidableEq V]
theorem cross_wing_far_in_tree (G F:SimpleGraph V) [DecidableRel G.Adj]
 (hseed:∀ v w,v≠w→¬F.Adj v w→G.Adj v w∨∃ z,G.Adj v z∧G.Adj z w)
 (a b:V) (r:V)
 (x y:(((G.deleteIncidenceSet a).deleteIncidenceSet b).connectedComponentMk r).supp)
 (hx:x.val∈wing G a b) (hy:y.val∈wing G b a)
 (hd:2<(((G.deleteIncidenceSet a).deleteIncidenceSet b).induce (((G.deleteIncidenceSet a).deleteIncidenceSet b).connectedComponentMk r).supp).dist x y):
 F.Adj x.val y.val := by
  classical
  let H:=(G.deleteIncidenceSet a).deleteIncidenceSet b
  let M:=H.connectedComponentMk r
  let T:=H.induce M.supp
  change 2<T.dist x y at hd
  obtain ⟨hxa,hxb,hxA,hxB⟩:=wing_mem G a b x.val hx
  obtain ⟨hyb,hya,hyB,hyA⟩:=wing_mem G b a y.val hy
  have hxy:x.val≠y.val:=fun h=>hxB (h ▸ hyB)
  have HAdj:∀ {u v:V},G.Adj u v→u≠a→u≠b→v≠a→v≠b→H.Adj u v:=by
    intro u v h hua hub hva hvb
    exact SimpleGraph.deleteIncidenceSet_adj.mpr ⟨SimpleGraph.deleteIncidenceSet_adj.mpr ⟨h,hua,hva⟩,hub,hvb⟩
  by_contra hF
  rcases hseed x.val y.val hxy hF with h|⟨z,h1,h2⟩
  · have hh:T.Adj x y:=HAdj h hxa hxb hya hyb
    have hdist:=SimpleGraph.dist_eq_one_iff_adj.mpr hh
    omega
  · have hza:z≠a:=fun h=>hyA (h ▸ h2.symm)
    have hzb:z≠b:=fun h=>hxB (h ▸ h1)
    have hh1:=HAdj h1 hxa hxb hza hzb
    have hh2:=HAdj h2 hza hzb hya hyb
    let Z:M.supp:=⟨z,(M.mem_supp_congr_adj hh1).mp x.property⟩
    have h1':T.Adj x Z:=hh1
    have h2':T.Adj Z y:=hh2
    have hdist:=T.dist_le (SimpleGraph.Walk.cons h1' (SimpleGraph.Walk.cons h2' SimpleGraph.Walk.nil))
    simp at hdist
    omega
#print axioms cross_wing_far_in_tree
end SeedTwoHub
