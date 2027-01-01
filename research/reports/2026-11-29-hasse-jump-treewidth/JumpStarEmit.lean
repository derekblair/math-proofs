import JumpStarNames

/-! # Numeric emission of network triples and the prime threshold -/

namespace JumpStar.Matrix
open HasseTreedepth Param HasseStarForest CliqueNetwork
open HasseJump.AnchorOrder (Batch)

def vertex (B x : ℕ) := B * (x+1) + (x+1)^2

def emit (k m B C U H W : ℕ) (ps : Pairs) (s : Key) : HasseJump.AnchorOrder.Item :=
  let a := s.2.1
  let x := s.2.2.1
  let y := s.2.2.2
  let ij := ps.getD a (0,0)
  let K := 1+2*m+k
  bif decide (s.1 = 0) then (0,1,W*(H+2*m)+U)
  else bif decide (s.1 = 1) then (1+a,1+m+a,W*2+(vertex B x+C*vertex B y))
  else bif decide (s.1 = 2) then
    (1+a,(bif decide (a+1 < m) then 2+a else K),W*(H+2*(m-1-a))+x)
  else bif decide (s.1 = 3) then (1+m+a,1+2*m+ij.1,W*1+vertex B x)
  else bif decide (s.1 = 4) then (1+m+a,1+2*m+ij.2,W*1+C*vertex B x)
  else (1+2*m+a,K,W*(k-1)+((k-1-a)+C*a)*vertex B x)

def records (k n m B C U H W : ℕ) (ps es : Pairs) :=
  (keys k n m U es).map (emit k m B C U H W ps)

def assemble (k n m B C U H W : ℕ) (ps es : Pairs) : Batch :=
  let K := 1+2*m+k
  let T := W*(H+2*m)+U
  let xs := records k n m B C U H W ps es
  let D := 2+K+(T+1+(xs.map fun e => e.2.2).sum)+n
  (k,D,K,T,xs)

def build (q : Tables) : Batch :=
  let k := q.1
  let n := q.2.1
  assemble k n q.2.2.1.length (radixB k n) (radixC k n) (radixU k n)
    (radixH k n) (radixW k n) q.2.2.1 q.2.2.2

def packet (q : ℕ × GraphCode) := build (tables q)

variable (g : GraphCode) {k : ℕ} (hk : 2 ≤ k)

private theorem upper (e : (net g hk).Item) :
    (family (net g hk)).upper e = (Cut.dstNode (net g hk).dst e).val := by
  change (((net g hk).dst e).map Fin.val).getD _ = _
  unfold Cut.dstNode
  cases (net g hk).dst e <;> rfl

set_option maxHeartbeats 1000000 in
theorem emit_key (s : Names g hk) :
    let t := net g hk
    emit k t.m t.B t.C t.U t.H t.W (pairs k) (key g hk s) =
      (family t).row (item g hk s) := by
  rcases s with z | ⟨a,⟨⟨x,y⟩,h⟩⟩ | ⟨a,q⟩ | ⟨a,x⟩ | ⟨a,y⟩ | ⟨i,x⟩
  · rfl
  · rfl
  · refine Prod.ext rfl (Prod.ext ?_ rfl)
    change (bif decide (a.val+1 < (net g hk).m) then 2+a.val else 1+2*(net g hk).m+k) =
      (family (net g hk)).upper (.carry a q)
    rw [upper]
    change _ = (Cut.dstNode (dst (net g hk).sh) (.carry a q)).val
    rw [dstNode_val_carry]
    by_cases h : a.val+1 < (net g hk).m
    · rw [decide_eq_true h,Bool.cond_true,ite_eq_left h]
    · rw [decide_eq_false h,Bool.cond_false,ite_eq_right h]
  · simp only [key,emit,pair_at g hk]; rfl
  · simp only [key,emit,pair_at g hk]; rfl
  · let t := net g hk
    refine Prod.ext rfl (Prod.ext rfl ?_)
    change t.W*(k-1)+((k-1-i.val)+t.C*i.val)*vertex t.B x.val =
      t.W*(k-1)+(dL t.sh i+t.C*dR t.sh i)*vertex t.B x.val
    rw [left_count g hk,right_count g hk]

private theorem numbered {G : PartiteClique.PartiteGraph k} (t : Network k G)
    {A : Type} [FinEnum A] (e : t.Item ≃ A) :
    (FinEnum.toList A).map (fun s => (family t).row (e.symm s)) =
      (packetFor t (e.trans FinEnum.equiv)).2.2.2.2 := by
  simp only [FinEnum.toList,List.map_map,packetFor,HasseJump.AnchorOrder.Family.packet,
    Function.comp_def,Equiv.symm_trans_apply]

theorem records_eq :
    let t := net g hk
    records k g.m t.m t.B t.C t.U t.H t.W (pairs k) (arcs g.m (rowsOf g.adj)) =
      (packetFor t (numbering g hk)).2.2.2.2 := by
  dsimp only
  rw [records,← all_keys g hk,List.map_map]
  trans (FinEnum.toList (Names g hk)).map (fun s => (family (net g hk)).row (item g hk s))
  · exact List.map_congr_left fun s _ => emit_key g hk s
  exact numbered (net g hk) (names g hk)

private theorem finish {G : PartiteClique.PartiteGraph k} (t : Network k G)
    {b : ℕ} (r : t.Item ≃ Fin b) :
    (k,2+(1+2*t.m+k)+(t.W*(t.H+2*t.m)+t.U+1+∑ e, t.d e)+G.N,
      1+2*t.m+k,t.W*(t.H+2*t.m)+t.U,(packetFor t r).2.2.2.2) = packetFor t r := rfl

theorem packet_eq :
    packet (k,g) = packetFor (net g hk) (numbering g hk) := by
  let t := net g hk
  let r := numbering g hk
  have total : ((packetFor t r).2.2.2.2.map fun e => e.2.2).sum = ∑ e, t.d e := by
    rw [← r.symm.sum_comp t.d,FinEnum.sum_univ_eq,FinEnum.toList_fin]
    simp only [packetFor,HasseJump.AnchorOrder.Family.packet,List.map_map,
      Function.comp_def,HasseJump.AnchorOrder.Family.row,family]
  simp only [packet,build,tables,pair_length g hk]
  change assemble k g.m t.m t.B t.C t.U t.H t.W (pairs k) (arcs g.m (rowsOf g.adj)) = _
  dsimp only [assemble]
  rw [records_eq g hk,total]
  exact finish t r

#print axioms vertex
#print axioms emit
#print axioms records
#print axioms assemble
#print axioms build
#print axioms packet
#print axioms emit_key
#print axioms records_eq
#print axioms packet_eq
end JumpStar.Matrix
