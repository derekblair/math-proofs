module
public import GP2CoreA
/- Module port of the public GP2 proof at eafcfaba38f1ea510388d6dfbfe6f6fb493d652f. Split and exported for Comparator. -/
@[expose] public section

namespace ParityKS
def rotateDir : QuarterTurn→RayDir→RayDir
  | .zero,d=>d
  | .one,.north=>.east
  | .one,.east=>.south
  | .one,.south=>.west
  | .one,.west=>.north
  | .two,.north=>.south
  | .two,.east=>.west
  | .two,.south=>.north
  | .two,.west=>.east
  | .three,.north=>.west
  | .three,.east=>.north
  | .three,.south=>.east
  | .three,.west=>.south
def rotateI (r:QuarterTurn) (p:IXY) : IXY :=
  match r with
  | .zero=>p
  | .one=>(p.2,6-p.1)
  | .two=>(6-p.1,6-p.2)
  | .three=>(6-p.2,p.1)
theorem rotateI_close (r:QuarterTurn) (p q:IXY) :
    iClose (rotateI r p) (rotateI r q)↔iClose p q := by
  cases r <;> simp [rotateI,iClose] <;> omega
theorem rotateI_ray (r:QuarterTurn) (d:RayDir) (s:Nat) :
    rotateI r (rayPoint d s)=rayPoint (rotateDir r d) s := by
  cases r <;> cases d <;> simp [rotateI,rayPoint,rotateDir] <;> omega
theorem rotateI_nat (r:QuarterTurn) (p:XY) (hp:p.1≤6∧p.2≤6) :
    rotateI r (asIXY p)=asIXY (rotateAt 0 0 r p) := by
  cases r <;> simp [rotateI,asIXY,rotateAt] <;> omega
theorem rotateDir_inj (r:QuarterTurn) (d e:RayDir) (he:rotateDir r d=rotateDir r e) : d=e := by
  cases r <;> cases d <;> cases e <;> simp_all [rotateDir]
theorem rotateDir_surj (r:QuarterTurn) (d:RayDir) : ∃ e,rotateDir r e=d := by
  cases r <;> cases d <;> first | exact ⟨.north,rfl⟩ | exact ⟨.south,rfl⟩ | exact ⟨.west,rfl⟩ | exact ⟨.east,rfl⟩
#print axioms rotateI_ray
#print axioms rotateDir_surj
end ParityKS

namespace ParityKS
def fixedCorridor (odd:Bool) : List XY := parityWire 45 45 odd
def corridorInterior (odd:Bool) : List XY :=
   (fixedCorridor odd).filter fun p=>decide (0<p.1∧p.1<96)
theorem fixedCorridor_interface (odd:Bool) : HorizontalPatch (fixedCorridor odd) 96 :=
    parityWire_interface 45 45 odd
theorem fixedCorridor_parity (odd:Bool) : ((fixedCorridor odd).length-1)%2=odd.toNat := by
  cases odd <;> decide
theorem fixedCorridor_bounds (odd:Bool) (p:XY) (hp:p∈fixedCorridor odd) :
    p.1≤96∧1≤p.2∧p.2≤4 := by
  have hh:(fixedCorridor odd).all (fun a=>decide (a.1≤96∧1≤a.2∧a.2≤4))=true:=by
    cases odd <;> decide
  exact of_decide_eq_true (List.all_eq_true.mp hh p hp)
theorem fixedCorridor_nearEnds (odd:Bool) (p:XY) (hp:p∈fixedCorridor odd)
    (h:p.1≤12∨84≤p.1) : p.2=1 := by
  have hh:(fixedCorridor odd).all (fun a=>decide ((a.1≤12∨84≤a.1)→a.2=1))=true:=by
    cases odd <;> decide
  exact of_decide_eq_true (List.all_eq_true.mp hh p hp) h
theorem fixedCorridor_endPoints (odd:Bool) (i:Nat) (hi:i≤96) (h:i≤12∨84≤i) :
    (i,1)∈fixedCorridor odd := by
  have hh:(List.range 97).all (fun j=>decide ((j≤12∨84≤j)→(j,1)∈fixedCorridor odd))=true:=by
    cases odd <;> decide
  exact of_decide_eq_true (List.all_eq_true.mp hh i (List.mem_range.mpr (by omega))) h
theorem fixedCorridor_endEdges (odd:Bool) (i:Nat) (hi:i<96) (h:i≤11∨84≤i) :
    ((i,1),(i+1,1))∈pathEdges (fixedCorridor odd) := by
  have hh:(List.range 96).all (fun j=>decide ((j≤11∨84≤j)→((j,1),(j+1,1))∈pathEdges (fixedCorridor odd)))=true:=by
    cases odd <;> decide
  exact of_decide_eq_true (List.all_eq_true.mp hh i (List.mem_range.mpr hi)) h
theorem fixedCorridor_interior (odd:Bool) (p:XY) :
    p∈fixedCorridor odd ↔ p=(0,1)∨p=(96,1)∨p∈corridorInterior odd := by
  constructor
  · intro hp
    have hh:=(fixedCorridor_interface odd).2.2.2 p hp
    by_cases h:p.1=0
    · exact Or.inl (hh.2.1 h)
    by_cases he:p.1=96
    · exact Or.inr (Or.inl (hh.2.2 he))
    exact Or.inr (Or.inr (List.mem_filter.mpr ⟨hp,by simp; omega⟩))
  · rintro (rfl|rfl|h)
    · exact fixedCorridor_endPoints odd 0 (by omega) (by omega)
    · exact fixedCorridor_endPoints odd 96 (by omega) (by omega)
    · exact (List.mem_filter.mp h).1
#print axioms fixedCorridor_parity
#print axioms fixedCorridor_nearEnds
#print axioms fixedCorridor_endEdges
#print axioms fixedCorridor_interior
end ParityKS

namespace ParityKS
def corridorAt (x y:Nat) (vertical:Bool) (p:XY) : XY :=
  if vertical then (100*x+(p.2-1),100*y+2+p.1)
  else (100*x+2+p.1,100*y+(p.2-1))
def centerLocal (z p:XY) : IXY :=
  ((p.1:Int)-100*(z.1:Int)+3,(p.2:Int)-100*(z.2:Int)+3)
theorem centerLocal_close (z p q:XY) : iClose (centerLocal z p) (centerLocal z q)↔closeXY p q := by
  unfold centerLocal iClose closeXY
  simp <;> omega
theorem corridorAt_near (x y:Nat) (vertical odd:Bool) (p:XY) (hp:p∈fixedCorridor odd) :
    (unitRect (if vertical then .north x y else .east x y)).nearScaled 100 10 (corridorAt x y vertical p) := by
  have hh:=fixedCorridor_bounds odd p hp
  cases vertical <;> simp [unitRect,Rect.nearScaled,corridorAt] <;> omega
theorem corridorAt_startRay (x y:Nat) (vertical odd:Bool) (p:XY) (hp:p∈corridorInterior odd)
    (hn:nearXY 12 (corridorAt x y vertical p) (100*x,100*y)) :
    3≤2+p.1 ∧ 2+p.1≤12 ∧
    centerLocal (x,y) (corridorAt x y vertical p)=rayPoint (if vertical then .east else .south) (2+p.1) := by
  have hh:=List.mem_filter.mp hp
  have h1:0<p.1∧p.1<96:=of_decide_eq_true hh.2
  have he:p.1≤12:=by cases vertical <;> simp [nearXY,corridorAt] at hn <;> omega
  have hy:=fixedCorridor_nearEnds odd p hh.1 (Or.inl he)
  cases vertical <;> simp [corridorAt,centerLocal,rayPoint,hy,nearXY] at hn ⊢ <;> omega
theorem corridorAt_endRay (x y:Nat) (vertical odd:Bool) (p:XY) (hp:p∈corridorInterior odd)
    (hn:nearXY 12 (corridorAt x y vertical p)
      (if vertical then (100*x,100*(y+1)) else (100*(x+1),100*y))) :
    3≤98-p.1 ∧ 98-p.1≤12 ∧
    centerLocal (if vertical then (x,y+1) else (x+1,y)) (corridorAt x y vertical p)
      =rayPoint (if vertical then .west else .north) (98-p.1) := by
  have hh:=List.mem_filter.mp hp
  have h1:0<p.1∧p.1<96:=of_decide_eq_true hh.2
  have he:84≤p.1:=by cases vertical <;> simp [nearXY,corridorAt] at hn <;> omega
  have hy:=fixedCorridor_nearEnds odd p hh.1 (Or.inr he)
  cases vertical <;> simp [corridorAt,centerLocal,rayPoint,hy,nearXY] at hn ⊢ <;> omega
#print axioms corridorAt_near
#print axioms corridorAt_startRay
#print axioms corridorAt_endRay
end ParityKS

namespace ParityKS
theorem near_vertex_owner (r:Rect) (z p:XY) (hp:r.nearScaled 100 10 p)
    (hn:nearXY 12 p (100*z.1,100*z.2)) : r.contains z := by
  unfold Rect.nearScaled nearXY Rect.contains at *
  omega
def tileAt (z:XY) (r:QuarterTurn) (p:XY) : XY :=
    rotateAt (100*z.1-3) (100*z.2-3) r p
def goodCenter (z:XY) : Prop := 1≤z.1∧1≤z.2
theorem tilePoints_bounds (k:TileType) (p:XY) (hp:p∈tilePoints k) :
    1≤p.1∧p.1≤5∧1≤p.2∧p.2≤5 := by
  have hh:(tilePoints k).all (fun a=>decide (1≤a.1∧a.1≤5∧1≤a.2∧a.2≤5))=true:=by cases k <;> decide
  exact of_decide_eq_true (List.all_eq_true.mp hh p hp)
theorem tileAt_near (k:TileType) (z:XY) (r:QuarterTurn) (p:XY) (hz:goodCenter z) (hp:p∈tilePoints k) :
    (unitRect (.node z.1 z.2)).nearScaled 100 10 (tileAt z r p) := by
  have hh:=tilePoints_bounds k p hp
  cases r <;> simp [tileAt,rotateAt,unitRect,Rect.nearScaled,goodCenter] at hz ⊢ <;> omega
theorem tileAt_center (k:TileType) (z:XY) (r:QuarterTurn) (p:XY) (hz:goodCenter z) (hp:p∈tilePoints k) :
    centerLocal z (tileAt z r p)=rotateI r (asIXY p) := by
  have hh:=tilePoints_bounds k p hp
  cases r <;> simp [centerLocal,tileAt,rotateAt,rotateI,asIXY,goodCenter] at hz ⊢ <;> omega
def inverseTurn : QuarterTurn→QuarterTurn
  | .zero=>.zero | .one=>.three | .two=>.two | .three=>.one
theorem rotateI_inverse (r:QuarterTurn) (p:IXY) : rotateI (inverseTurn r) (rotateI r p)=p := by
  cases r <;> apply Prod.ext <;> simp [inverseTurn,rotateI] <;> omega
def tileLocal (z:XY) (r:QuarterTurn) (p:XY) : IXY := rotateI (inverseTurn r) (centerLocal z p)
theorem tileLocal_close (z:XY) (r:QuarterTurn) (p q:XY) :
    iClose (tileLocal z r p) (tileLocal z r q)↔closeXY p q := by
  rw [tileLocal,tileLocal,rotateI_close,centerLocal_close]
theorem tileLocal_of_tile (k:TileType) (z:XY) (r:QuarterTurn) (p:XY) (hz:goodCenter z) (hp:p∈tilePoints k) :
    tileLocal z r (tileAt z r p)=asIXY p := by rw [tileLocal,tileAt_center k z r p hz hp,rotateI_inverse]
theorem tileLocal_ray (z:XY) (r:QuarterTurn) (p:XY) (d:RayDir) (s:Nat)
    (h:centerLocal z p=rayPoint (rotateDir r d) s) : tileLocal z r p=rayPoint d s := by
  rw [tileLocal,h,←rotateI_ray,rotateI_inverse]
theorem tileLocal_inj (z:XY) (r:QuarterTurn) (p q:XY) (h:tileLocal z r p=tileLocal z r q) : p=q := by
  cases r <;> simp [tileLocal,inverseTurn,centerLocal,rotateI,Prod.mk.injEq] at h <;> apply Prod.ext <;> omega
#print axioms near_vertex_owner
#print axioms tileLocal_of_tile
#print axioms tileLocal_ray
#print axioms tileLocal_inj
end ParityKS

namespace ParityKS
theorem tile_star_triangle (k:TileType) (len:RayDir→Nat) (p q t:IXY)
    (hp:starPoint (tilePoints k) (tileDirs k) len p)
    (hq:starPoint (tilePoints k) (tileDirs k) len q)
    (ht:starPoint (tilePoints k) (tileDirs k) len t)
    (hn:p≠q∧p≠t∧q≠t) (hc:iClose p q∧iClose p t∧iClose q t) :
    k=.factor ∧ (∃ a∈tilePoints k,p=asIXY a) ∧
      (∃ a∈tilePoints k,q=asIXY a) ∧ (∃ a∈tilePoints k,t=asIXY a) := by
  rcases tile_star_pairs k len p q hp hq hn.1 hc.1 with hb|hw|hw
  · obtain ⟨a,ha,b,hb,rfl,rfl⟩:=hb
    by_cases hk:k=.factor
    · refine ⟨hk,⟨a,ha,rfl⟩,⟨b,hb,rfl⟩,?_⟩
      rcases ht with ⟨c,hc',rfl⟩|⟨d,hd,s,hs,hl,rfl⟩
      · exact ⟨c,hc',rfl⟩
      · have h1:=(tile_seam k d hd s hs a ha).mp hc.2.1
        have h2:=(tile_seam k d hd s hs b hb).mp hc.2.2
        exact False.elim (hn.1 (congrArg asIXY (h1.2.trans h2.2.symm)))
    · have he:a≠b:=fun e=>hn.1 (congrArg asIXY e)
      rcases (tile_internal_pair k hk a b ha hb he).mp hc.1 with he|he
      · rcases tile_star_internal_noThird k len (a,b) he t ht hc.2.1 hc.2.2 with h|h
        · exact False.elim (hn.2.1 h.symm)
        · exact False.elim (hn.2.2 h.symm)
      · rcases tile_star_internal_noThird k len (b,a) he t ht hc.2.2 hc.2.1 with h|h
        · exact False.elim (hn.2.2 h.symm)
        · exact False.elim (hn.2.1 h.symm)
  · rcases tile_star_link_noThird k len p q t hw ht hc.2.1 hc.2.2 with h|h
    · exact False.elim (hn.2.1 h.symm)
    · exact False.elim (hn.2.2 h.symm)
  · rcases tile_star_link_noThird k len q p t hw ht hc.2.2 hc.2.1 with h|h
    · exact False.elim (hn.2.2 h.symm)
    · exact False.elim (hn.2.1 h.symm)
#print axioms tile_star_triangle
end ParityKS

namespace ParityKS
structure GridUnitLayout where
  nodes:List XY
  tile:XY→TileType×QuarterTurn
  edges:List (XY×Bool×Bool)
  nodesGood:∀ z∈nodes,goodCenter z
  edgeNodup:(edges.map fun e=>(e.1,e.2.1)).Nodup
  edgeStart:∀ e∈edges,e.1∈nodes
  edgeEnd:∀ e∈edges,(if e.2.1 then (e.1.1,e.1.2+1) else (e.1.1+1,e.1.2))∈nodes
  dirStart:∀ e∈edges, (if e.2.1 then RayDir.east else RayDir.south)∈
      (tileDirs (tile e.1).1).map (rotateDir (tile e.1).2)
  dirEnd:∀ e∈edges, let z:=if e.2.1 then (e.1.1,e.1.2+1) else (e.1.1+1,e.1.2)
      (if e.2.1 then RayDir.west else RayDir.north)∈(tileDirs (tile z).1).map (rotateDir (tile z).2)
def GridUnitLayout.tileSites (D:GridUnitLayout) (z:XY) : List XY :=
    (tilePoints (D.tile z).1).map (tileAt z (D.tile z).2)
def GridUnitLayout.edgeSites (_D:GridUnitLayout) (e:XY×Bool×Bool) : List XY :=
    (corridorInterior e.2.2).map (corridorAt e.1.1 e.1.2 e.2.1)
def GridUnitLayout.active (D:GridUnitLayout) : List XY :=
    D.nodes.flatMap D.tileSites ++ D.edges.flatMap D.edgeSites
def GridUnitLayout.owns (D:GridUnitLayout) (o:UnitOwner) (p:XY) : Prop :=
    match o with
    | .node x y => (x,y)∈D.nodes∧p∈D.tileSites (x,y)
    | .east x y => ∃ b:Bool,((x,y),false,b)∈D.edges∧p∈D.edgeSites ((x,y),false,b)
    | .north x y => ∃ b:Bool,((x,y),true,b)∈D.edges∧p∈D.edgeSites ((x,y),true,b)
theorem layout_owner (D:GridUnitLayout) (p:XY) (hp:p∈D.active) : ∃ o,D.owns o p := by
  rcases List.mem_append.mp hp with ht|he
  · obtain ⟨z,hz,hp'⟩:=List.mem_flatMap.mp ht
    exact ⟨.node z.1 z.2,hz,hp'⟩
  · obtain ⟨⟨⟨x,y⟩,v,b⟩,he,hp'⟩:=List.mem_flatMap.mp he
    cases v
    · exact ⟨.east x y,b,he,hp'⟩
    · exact ⟨.north x y,b,he,hp'⟩
theorem layout_owner_near (D:GridUnitLayout) (o:UnitOwner) (p:XY) (hp:D.owns o p) :
    (unitRect o).nearScaled 100 10 p := by
  cases o with
  | node x y=>
    obtain ⟨hz,hq⟩:=hp
    change p ∈ (tilePoints (D.tile (x,y)).1).map (tileAt (x,y) (D.tile (x,y)).2) at hq
    obtain ⟨q,hm,rfl⟩:=List.mem_map.mp hq
    exact tileAt_near (D.tile (x,y)).1 (x,y) (D.tile (x,y)).2 q (D.nodesGood _ hz) hm
  | east x y=>
    obtain ⟨b,_,hq⟩:=hp
    change p ∈ (corridorInterior b).map (corridorAt x y false) at hq
    obtain ⟨q,hm,rfl⟩:=List.mem_map.mp hq
    exact corridorAt_near x y false b q (List.mem_filter.mp hm).1
  | north x y=>
    obtain ⟨b,_,hq⟩:=hp
    change p ∈ (corridorInterior b).map (corridorAt x y true) at hq
    obtain ⟨q,hm,rfl⟩:=List.mem_map.mp hq
    exact corridorAt_near x y true b q (List.mem_filter.mp hm).1
theorem layout_near_star (D:GridUnitLayout) (z p:XY) (hp:p∈D.active) (hn:nearXY 12 p (100*z.1,100*z.2)) :
    starPoint (tilePoints (D.tile z).1) (tileDirs (D.tile z).1) (fun _=>12) (tileLocal z (D.tile z).2 p) := by
  obtain ⟨o,ho⟩:=layout_owner D p hp
  have hz:=near_vertex_owner _ z p (layout_owner_near D o p ho) hn
  have hz':= (unitRect_points o z).mp hz
  cases o with
  | node x y=>
    have he:z=(x,y):=by simpa [unitEnds] using hz'
    subst z
    obtain ⟨hm,hp'⟩:=ho
    obtain ⟨q,hq,rfl⟩:=List.mem_map.mp hp'
    exact Or.inl ⟨q,hq,tileLocal_of_tile _ _ _ _ (D.nodesGood _ hm) hq⟩
  | east x y=>
    obtain ⟨b,he,hp'⟩:=ho
    obtain ⟨q,hq,rfl⟩:=List.mem_map.mp hp'
    have hz'':z=(x,y)∨z=(x+1,y):=by simpa [unitEnds] using hz'
    rcases hz'' with rfl|rfl
    · obtain ⟨d,hd,hd'⟩:=List.mem_map.mp (D.dirStart ((x,y),false,b) he)
      obtain ⟨hl,hu,hv⟩:=corridorAt_startRay x y false b q hq hn
      exact Or.inr ⟨d,hd,2+q.1,hl,hu,tileLocal_ray _ _ _ _ _ (by simpa [hd'] using hv)⟩
    · obtain ⟨d,hd,hd'⟩:=List.mem_map.mp (D.dirEnd ((x,y),false,b) he)
      obtain ⟨hl,hu,hv⟩:=corridorAt_endRay x y false b q hq hn
      change rotateDir (D.tile (x+1,y)).2 d=.north at hd'
      exact Or.inr ⟨d,hd,98-q.1,hl,hu,tileLocal_ray _ _ _ _ _ (by simpa [hd'] using hv)⟩
  | north x y=>
    obtain ⟨b,he,hp'⟩:=ho
    obtain ⟨q,hq,rfl⟩:=List.mem_map.mp hp'
    have hz'':z=(x,y)∨z=(x,y+1):=by simpa [unitEnds] using hz'
    rcases hz'' with rfl|rfl
    · obtain ⟨d,hd,hd'⟩:=List.mem_map.mp (D.dirStart ((x,y),true,b) he)
      obtain ⟨hl,hu,hv⟩:=corridorAt_startRay x y true b q hq hn
      exact Or.inr ⟨d,hd,2+q.1,hl,hu,tileLocal_ray _ _ _ _ _ (by simpa [hd'] using hv)⟩
    · obtain ⟨d,hd,hd'⟩:=List.mem_map.mp (D.dirEnd ((x,y),true,b) he)
      obtain ⟨hl,hu,hv⟩:=corridorAt_endRay x y true b q hq hn
      change rotateDir (D.tile (x,y+1)).2 d=.west at hd'
      exact Or.inr ⟨d,hd,98-q.1,hl,hu,tileLocal_ray _ _ _ _ _ (by simpa [hd'] using hv)⟩
#print axioms layout_owner_near
#print axioms layout_near_star
end ParityKS

namespace ParityKS
theorem layout_near_vertex_node (D:GridUnitLayout) (z p:XY) (hp:p∈D.active) (hn:nearXY 12 p (100*z.1,100*z.2)) :
    z∈D.nodes := by
  obtain ⟨o,ho⟩:=layout_owner D p hp
  have hz:=near_vertex_owner _ z p (layout_owner_near D o p ho) hn
  have hz':=(unitRect_points o z).mp hz
  cases o with
  | node x y=>
    have he:z=(x,y):=by simpa [unitEnds] using hz'
    exact he ▸ ho.1
  | east x y=>
    obtain ⟨b,he,_⟩:=ho
    have hz'':z=(x,y)∨z=(x+1,y):=by simpa [unitEnds] using hz'
    rcases hz'' with rfl|rfl
    · exact D.edgeStart _ he
    · exact D.edgeEnd _ he
  | north x y=>
    obtain ⟨b,he,_⟩:=ho
    have hz'':z=(x,y)∨z=(x,y+1):=by simpa [unitEnds] using hz'
    rcases hz'' with rfl|rfl
    · exact D.edgeStart _ he
    · exact D.edgeEnd _ he
theorem layout_nearTriangle (D:GridUnitLayout) (z p q t:XY)
    (hp:p∈D.active) (hq:q∈D.active) (ht:t∈D.active)
    (h1:nearXY 12 p (100*z.1,100*z.2)) (h2:nearXY 12 q (100*z.1,100*z.2)) (h3:nearXY 12 t (100*z.1,100*z.2))
    (hn:p≠q∧p≠t∧q≠t) (hc:closeXY p q∧closeXY p t∧closeXY q t) :
    z∈D.nodes∧(D.tile z).1=.factor∧p∈D.tileSites z∧q∈D.tileSites z∧t∈D.tileSites z := by
  let R:=tileLocal z (D.tile z).2
  have hj:z∈D.nodes:=layout_near_vertex_node D z p hp h1
  have hn':R p≠R q∧R p≠R t∧R q≠R t:=
    ⟨fun he=>hn.1 (tileLocal_inj _ _ _ _ he),fun he=>hn.2.1 (tileLocal_inj _ _ _ _ he),fun he=>hn.2.2 (tileLocal_inj _ _ _ _ he)⟩
  have hc':iClose (R p) (R q)∧iClose (R p) (R t)∧iClose (R q) (R t):=
    ⟨(tileLocal_close _ _ _ _).mpr hc.1,(tileLocal_close _ _ _ _).mpr hc.2.1,(tileLocal_close _ _ _ _).mpr hc.2.2⟩
  obtain ⟨hk,ha,hb,hd⟩:=tile_star_triangle _ _ _ _ _
    (layout_near_star D z p hp h1) (layout_near_star D z q hq h2) (layout_near_star D z t ht h3) hn' hc'
  have go:∀ w,(∃ a∈tilePoints (D.tile z).1,R w=asIXY a)→w∈D.tileSites z:=by
    intro w hw
    obtain ⟨a,ha,he⟩:=hw
    exact List.mem_map.mpr ⟨a,ha,tileLocal_inj _ _ _ _ ((tileLocal_of_tile _ _ _ _ (D.nodesGood z hj) ha).trans he.symm)⟩
  exact ⟨hj,hk,go p ha,go q hb,go t hd⟩
#print axioms layout_nearTriangle
end ParityKS

namespace ParityKS
theorem corridorAt_close (x y:Nat) (v:Bool) (p q:XY) (hp:1≤p.2) (hq:1≤q.2) :
    closeXY (corridorAt x y v p) (corridorAt x y v q)↔closeXY p q := by
  cases v <;> simp [closeXY,corridorAt] <;> omega
theorem corridorAt_inj (x y:Nat) (v:Bool) (p q:XY) (hp:1≤p.2) (hq:1≤q.2)
    (he:corridorAt x y v p=corridorAt x y v q) : p=q := by
  cases v <;> simp [corridorAt,Prod.mk.injEq] at he <;> apply Prod.ext <;> omega
theorem induced_path_noTriangle (l:List XY) (h:InducedWire l) (p q t:XY)
    (hp:p∈l) (hq:q∈l) (ht:t∈l) (hn:p≠q∧p≠t∧q≠t) (hc:closeXY p q∧closeXY p t∧closeXY q t) : False := by
  rcases pathEdges_close l h p q hp hq hn.1 hc.1 with he|he
  · rcases pathEdges_noThird l h (p,q) he t ht hc.2.1 hc.2.2 with h|h
    · exact hn.2.1 h.symm
    · exact hn.2.2 h.symm
  · rcases pathEdges_noThird l h (q,p) he t ht hc.2.2 hc.2.1 with h|h
    · exact hn.2.2 h.symm
    · exact hn.2.1 h.symm
theorem corridor_noTriangle (D:GridUnitLayout) (e:XY×Bool×Bool) (p q t:XY)
    (hp:p∈D.edgeSites e) (hq:q∈D.edgeSites e) (ht:t∈D.edgeSites e)
    (hn:p≠q∧p≠t∧q≠t) (hc:closeXY p q∧closeXY p t∧closeXY q t) : False := by
  obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hp
  obtain ⟨b,hb,rfl⟩:=List.mem_map.mp hq
  obtain ⟨c,hc',rfl⟩:=List.mem_map.mp ht
  have ha':=(List.mem_filter.mp ha).1
  have hb':=(List.mem_filter.mp hb).1
  have hc'':=(List.mem_filter.mp hc').1
  have h1:=(fixedCorridor_bounds _ _ ha').2.1
  have h2:=(fixedCorridor_bounds _ _ hb').2.1
  have h3:=(fixedCorridor_bounds _ _ hc'').2.1
  exact induced_path_noTriangle _ (fixedCorridor_interface _).1 a b c ha' hb' hc''
    ⟨fun he=>hn.1 (congrArg _ he),fun he=>hn.2.1 (congrArg _ he),fun he=>hn.2.2 (congrArg _ he)⟩
    ⟨(corridorAt_close _ _ _ _ _ h1 h2).mp hc.1,(corridorAt_close _ _ _ _ _ h1 h3).mp hc.2.1,
      (corridorAt_close _ _ _ _ _ h2 h3).mp hc.2.2⟩
theorem edge_unique (D:GridUnitLayout) (z:XY) (v b c:Bool) (hb:(z,v,b)∈D.edges) (hc:(z,v,c)∈D.edges) : b=c := by
  obtain ⟨i,hi,he⟩:=List.getElem_of_mem hb
  obtain ⟨j,hj,hf⟩:=List.getElem_of_mem hc
  have hi':i<(D.edges.map fun e=>(e.1,e.2.1)).length:=by simpa using hi
  have hj':j<(D.edges.map fun e=>(e.1,e.2.1)).length:=by simpa using hj
  have heq:(D.edges.map fun e=>(e.1,e.2.1))[i]=(D.edges.map fun e=>(e.1,e.2.1))[j]:=by
    simp [List.getElem_map,he,hf]
  have hij: i=j:=(List.Nodup.getElem_inj D.edgeNodup).mp heq
  subst j
  exact congrArg (fun e:XY×Bool×Bool=>e.2.2) (he.symm.trans hf)
theorem tile_site_near12 (D:GridUnitLayout) (z p:XY) (hz:z∈D.nodes) (hp:p∈D.tileSites z) :
    nearXY 12 p (100*z.1,100*z.2) := by
  obtain ⟨q,hq,rfl⟩:=List.mem_map.mp hp
  have hh:=tileAt_near (D.tile z).1 z (D.tile z).2 q (D.nodesGood z hz) hq
  unfold Rect.nearScaled unitRect nearXY at *
  simp at hh ⊢
  omega
#print axioms corridor_noTriangle
#print axioms edge_unique
end ParityKS

namespace ParityKS
theorem layout_twoOwners_triangle (D:GridUnitLayout) (a b:UnitOwner) (p q t:XY)
    (ha:D.owns a p) (hb:D.owns b q) (he:a≠b)
    (hp:p∈D.active) (hq:q∈D.active) (ht:t∈D.active)
    (hn:p≠q∧p≠t∧q≠t) (hc:closeXY p q∧closeXY p t∧closeXY q t) :
    ∃ z∈D.nodes,(D.tile z).1=.factor∧p∈D.tileSites z∧q∈D.tileSites z∧t∈D.tileSites z := by
  have hpa:=layout_owner_near D a p ha
  have hqb:=layout_owner_near D b q hb
  obtain ⟨z,hz,hz'⟩:=rect_not_disjoint _ _ (unitRect_valid a) (unitRect_valid b) p q hpa hqb hc.1
  have hu:∀ u,(unitRect a).contains u→(unitRect b).contains u→u=z:=by
    intro u h1 h2
    exact unitRect_singleton a b he u z ⟨h1,h2⟩ ⟨hz,hz'⟩
  obtain ⟨h1,h2⟩:=singleton_owner_close _ _ z p q ⟨hz,hz'⟩ hu hpa hqb hc.1
  have h3:=nearXY_trans t p _ 1 11 (closeXY_near _ _ (close_symm _ _ hc.2.1)) h1
  exact ⟨z,layout_nearTriangle D z p q t hp hq ht (nearXY_mono 11 12 _ _ (by omega) h1)
    (nearXY_mono 11 12 _ _ (by omega) h2) h3 hn hc⟩
theorem layout_allTriangles (D:GridUnitLayout) (p q t:XY)
    (hp:p∈D.active) (hq:q∈D.active) (ht:t∈D.active)
    (hn:p≠q∧p≠t∧q≠t) (hc:closeXY p q∧closeXY p t∧closeXY q t) :
    ∃ z∈D.nodes,(D.tile z).1=.factor∧p∈D.tileSites z∧q∈D.tileSites z∧t∈D.tileSites z := by
  obtain ⟨a,ha⟩:=layout_owner D p hp
  obtain ⟨b,hb⟩:=layout_owner D q hq
  obtain ⟨c,hh⟩:=layout_owner D t ht
  by_cases hab:a=b
  · subst b
    by_cases hac:a=c
    · subst c
      cases a with
      | node x y=>
        exact ⟨(x,y),layout_nearTriangle D (x,y) p q t hp hq ht
          (tile_site_near12 D _ _ ha.1 ha.2) (tile_site_near12 D _ _ hb.1 hb.2)
          (tile_site_near12 D _ _ hh.1 hh.2) hn hc⟩
      | east x y=>
        obtain ⟨bp,hep,hsp⟩:=ha
        obtain ⟨bq,heq,hsq⟩:=hb
        obtain ⟨bt,het,hst⟩:=hh
        have e1:=edge_unique D (x,y) false bp bq hep heq
        have e2:=edge_unique D (x,y) false bp bt hep het
        subst bq; subst bt
        exact False.elim (corridor_noTriangle D ((x,y),false,bp) p q t hsp hsq hst hn hc)
      | north x y=>
        obtain ⟨bp,hep,hsp⟩:=ha
        obtain ⟨bq,heq,hsq⟩:=hb
        obtain ⟨bt,het,hst⟩:=hh
        have e1:=edge_unique D (x,y) true bp bq hep heq
        have e2:=edge_unique D (x,y) true bp bt hep het
        subst bq; subst bt
        exact False.elim (corridor_noTriangle D ((x,y),true,bp) p q t hsp hsq hst hn hc)
    · obtain ⟨z,hz,hk,hp',ht',hq'⟩:=layout_twoOwners_triangle D a c p t q ha hh hac hp ht hq
        ⟨hn.2.1,hn.1,Ne.symm hn.2.2⟩ ⟨hc.2.1,hc.1,close_symm _ _ hc.2.2⟩
      exact ⟨z,hz,hk,hp',hq',ht'⟩
  · exact layout_twoOwners_triangle D a b p q t ha hb hab hp hq ht hn hc
#print axioms layout_allTriangles
end ParityKS

namespace ParityKS
def GridUnitLayout.factorNodes (D:GridUnitLayout) : List XY :=
    D.nodes.filter (fun z=>decide ((D.tile z).1=.factor))
def GridUnitLayout.factorPlace (D:GridUnitLayout) (g:Nat) : XY→XY :=
    let z:=D.factorNodes[g]?.getD (1,1)
    tileAt z (D.tile z).2
def GridUnitLayout.sameFactor (D:GridUnitLayout) (p q:XY) : Bool :=
    D.factorNodes.any (fun z=>decide (p∈D.tileSites z∧q∈D.tileSites z))
def GridUnitLayout.closeWires (D:GridUnitLayout) : List (XY×XY) :=
    (D.active.flatMap fun p=>D.active.map fun q=>(p,q)).filter fun a=>
        decide (a.1≠a.2∧closeXY a.1 a.2) && !D.sameFactor a.1 a.2
theorem sameFactor_iff (D:GridUnitLayout) (p q:XY) :
    D.sameFactor p q=true ↔ ∃ z∈D.factorNodes,p∈D.tileSites z∧q∈D.tileSites z := by
  simp [GridUnitLayout.sameFactor,List.any_eq_true]
theorem closeWires_mem (D:GridUnitLayout) (p q:XY) :
    (p,q)∈D.closeWires↔p∈D.active∧q∈D.active∧p≠q∧closeXY p q∧D.sameFactor p q=false := by
  unfold GridUnitLayout.closeWires
  rw [List.mem_filter]
  constructor
  · rintro ⟨hm,hc⟩
    obtain ⟨a,ha,hb⟩:=List.mem_flatMap.mp hm
    obtain ⟨b,hb',he⟩:=List.mem_map.mp hb
    obtain ⟨rfl,rfl⟩:=Prod.mk.inj he
    simp at hc
    exact ⟨ha,hb',hc.1.1,hc.1.2,hc.2⟩
  · rintro ⟨hp,hq,hn,hc,hs⟩
    exact ⟨List.mem_flatMap.mpr ⟨p,hp,List.mem_map.mpr ⟨q,hq,rfl⟩⟩,by simp [hn,hc,hs]⟩
theorem factorPlace_sites (D:GridUnitLayout) (g:Nat) (hg:g<D.factorNodes.length) :
    placed D.factorPlace g=D.tileSites D.factorNodes[g] := by
  have hm:=List.getElem_mem hg
  have hk : (D.tile D.factorNodes[g]).1=.factor:=of_decide_eq_true (List.mem_filter.mp hm).2
  simp [placed,GridUnitLayout.factorPlace,GridUnitLayout.tileSites,List.getElem?_eq_getElem hg,hk,tilePoints]
theorem factorSite_active (D:GridUnitLayout) (z p:XY) (hz:z∈D.factorNodes) (hp:p∈D.tileSites z) : p∈D.active := by
  exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨z,(List.mem_filter.mp hz).1,hp⟩)
theorem sameFactor_index (D:GridUnitLayout) (p q:XY) :
    D.sameFactor p q=true↔∃ g<D.factorNodes.length,p∈placed D.factorPlace g∧q∈placed D.factorPlace g := by
  rw [sameFactor_iff]
  constructor
  · rintro ⟨z,hz,hp,hq⟩
    obtain ⟨g,hg,rfl⟩:=List.getElem_of_mem hz
    exact ⟨g,hg,by rw [factorPlace_sites D g hg]; exact ⟨hp,hq⟩⟩
  · rintro ⟨g,hg,hp,hq⟩
    rw [factorPlace_sites D g hg] at hp hq
    exact ⟨D.factorNodes[g],List.getElem_mem hg,hp,hq⟩
theorem closeWires_noThird (D:GridUnitLayout) (p q t:XY)
    (ha:(p,q)∈D.closeWires) (ht:t∈D.active) (h1:closeXY p t) (h2:closeXY q t) :
    t=p∨t=q := by
  obtain ⟨hp,hq,hn,hc,hs⟩:=(closeWires_mem D p q).mp ha
  by_cases he:t=p
  · exact Or.inl he
  by_cases he':t=q
  · exact Or.inr he'
  obtain ⟨z,hz,hk,hp',hq',_⟩:=layout_allTriangles D p q t hp hq ht ⟨hn,Ne.symm he,Ne.symm he'⟩ ⟨hc,h1,h2⟩
  have hm:z∈D.factorNodes:=List.mem_filter.mpr ⟨hz,by simp [hk]⟩
  have hh:=(sameFactor_iff D p q).mpr ⟨z,hm,hp',hq'⟩
  simp [hs] at hh
theorem factorSites_disjoint (D:GridUnitLayout) (g h:Nat) (hg:g<D.factorNodes.length) (hh:h<D.factorNodes.length)
    (hn:g≠h) (hnodes:D.nodes.Nodup) (p:XY) (hp:p∈placed D.factorPlace g) :
    p∉placed D.factorPlace h := by
  have hn':D.factorNodes.Nodup:=hnodes.filter _
  have he:D.factorNodes[g]≠D.factorNodes[h]:=fun eq=>hn ((List.Nodup.getElem_inj hn').mp eq)
  rw [factorPlace_sites D g hg] at hp
  rw [factorPlace_sites D h hh]
  intro hq
  have ha:=layout_owner_near D (.node D.factorNodes[g].1 D.factorNodes[g].2) p
    (show D.owns (.node D.factorNodes[g].1 D.factorNodes[g].2) p from ⟨(List.mem_filter.mp (List.getElem_mem hg)).1,hp⟩)
  have hb:=layout_owner_near D (.node D.factorNodes[h].1 D.factorNodes[h].2) p
    (show D.owns (.node D.factorNodes[h].1 D.factorNodes[h].2) p from ⟨(List.mem_filter.mp (List.getElem_mem hh)).1,hq⟩)
  simp only [unitRect,Rect.nearScaled] at ha hb
  have hx:D.factorNodes[g].1=D.factorNodes[h].1:=by omega
  have hy:D.factorNodes[g].2=D.factorNodes[h].2:=by omega
  exact he (Prod.ext hx hy)
theorem unitLayout_pairGeometry (D:GridUnitLayout) (ports:List (List Nat)) (hl:ports.length=D.factorNodes.length) (hn:D.nodes.Nodup) :
    PairGeometry (gadgetPar D.active) ports D.factorPlace D.closeWires := by
  apply pair_geometry_from_rotations
  · intro g h hg hh he p hp
    rw [hl] at hg hh
    exact factorSites_disjoint D g h hg hh he hn p hp
  · intro p q hp hq hn' hc
    have hp':p∈D.active:=by simpa [gadgetPar] using hp
    have hq':q∈D.active:=by simpa [gadgetPar] using hq
    by_cases he:D.sameFactor p q=true
    · exact Or.inr (by rw [hl]; exact (sameFactor_index _ _ _).mp he)
    · exact Or.inl (Or.inl ((closeWires_mem D p q).mpr ⟨hp',hq',hn',hc,by simpa using he⟩))
  · intro a ha
    obtain ⟨hp,hq,he,hc,hs⟩:=(closeWires_mem D a.1 a.2).mp ha
    refine ⟨by simpa [gadgetPar] using hp,by simpa [gadgetPar] using hq,he,hc,?_,?_⟩
    · intro t ht h1 h2
      exact closeWires_noThird _ _ _ _ ha (by simpa [gadgetPar] using ht) h1 h2
    · intro g hg h
      have hh:D.sameFactor a.1 a.2=true:=(sameFactor_index _ _ _).mpr ⟨g,by omega,h⟩
      simp [hs] at hh
  · intro g hg
    unfold GridUnitLayout.factorPlace tileAt
    exact ⟨_,_,_,rfl⟩
  · intro g hg p hp
    rw [hl] at hg
    have hm:D.factorPlace g p∈placed D.factorPlace g:=List.mem_map.mpr ⟨p,hp,rfl⟩
    rw [factorPlace_sites D g hg] at hm
    have he:=factorSite_active D D.factorNodes[g] (D.factorPlace g p) (List.getElem_mem hg) hm
    simpa [gadgetPar] using he
#print axioms unitLayout_pairGeometry
end ParityKS

namespace ParityKS
theorem tile_site_near2 (D:GridUnitLayout) (z p:XY) (hz:z∈D.nodes) (hp:p∈D.tileSites z) :
    nearXY 2 p (100*z.1,100*z.2) := by
  obtain ⟨q,hq,rfl⟩:=List.mem_map.mp hp
  have hh:=tilePoints_bounds (D.tile z).1 q hq
  have hgood:=D.nodesGood z hz
  cases hr:D.tile z <;> rename_i k r
  cases r <;> simp [tileAt,rotateAt,nearXY] <;> unfold goodCenter at hgood <;> omega
theorem centerLocal_near2 (z p:XY) (h:nearXY 2 p (100*z.1,100*z.2)) :
    1≤(centerLocal z p).1∧(centerLocal z p).1≤5∧1≤(centerLocal z p).2∧(centerLocal z p).2≤5 := by
  unfold nearXY centerLocal at *
  simp
  omega
theorem ray_not_center2 (d:RayDir) (s:Nat) (hs:3≤s) :
    ¬ (1≤(rayPoint d s).1∧(rayPoint d s).1≤5∧1≤(rayPoint d s).2∧(rayPoint d s).2≤5) := by
  cases d <;> simp [rayPoint] <;> omega
theorem node_edge_disjoint (D:GridUnitLayout) (z:XY) (e:XY×Bool×Bool) (p:XY)
    (hz:z∈D.nodes) (hp:p∈D.tileSites z) (hq:p∈D.edgeSites e) : False := by

  obtain ⟨q,hq',rfl⟩:=List.mem_map.mp hq
  have h2:=tile_site_near2 D z _ hz hp
  have h12:=nearXY_mono 2 12 _ _ (by omega) h2
  have hqmem:=List.mem_filter.mp hq'
  have hqb:0<q.1∧q.1<96:=of_decide_eq_true hqmem.2
  have hnear:=corridorAt_near e.1.1 e.1.2 e.2.1 e.2.2 q hqmem.1
  have he:=near_vertex_owner _ z _ hnear h12
  rcases e with ⟨⟨x,y⟩,v,b⟩
  cases v
  · have he':z=(x,y)∨z=(x+1,y):=by simpa [unitRect_points,unitEnds] using he
    rcases he' with rfl|rfl <;> simp [nearXY,corridorAt] at h2 <;> omega
  · have he':z=(x,y)∨z=(x,y+1):=by simpa [unitRect_points,unitEnds] using he
    rcases he' with rfl|rfl <;> simp [nearXY,corridorAt] at h2 <;> omega
#print axioms node_edge_disjoint
end ParityKS

namespace ParityKS
theorem rayPort_at_two (d:RayDir) : asIXY (rayPort d)=rayPoint d 2 := by cases d <;> decide
theorem corridor_start_chart (x y:Nat) (v:Bool) (s:Nat) (hs:2≤s) :
    centerLocal (x,y) (corridorAt x y v (s-2,1))=rayPoint (if v then .east else .south) s := by
  cases v <;> simp [centerLocal,corridorAt,rayPoint] <;> omega
theorem corridor_end_chart (x y:Nat) (v:Bool) (s:Nat) (hs:s≤98) :
    centerLocal (if v then (x,y+1) else (x+1,y)) (corridorAt x y v (98-s,1))=
      rayPoint (if v then .west else .north) s := by
  cases v <;> simp [centerLocal,corridorAt,rayPoint] <;> omega
def edgePath (e:XY×Bool×Bool) : List XY :=
    (fixedCorridor e.2.2).map (corridorAt e.1.1 e.1.2 e.2.1)
def EdgeAtStart (e:XY×Bool×Bool) (z:XY) (d:RayDir) : Prop :=
    z=e.1∧d=(if e.2.1 then .east else .south)
def EdgeAtEnd (e:XY×Bool×Bool) (z:XY) (d:RayDir) : Prop :=
    z=(if e.2.1 then (e.1.1,e.1.2+1) else (e.1.1+1,e.1.2))∧d=(if e.2.1 then .west else .north)
def PortCoverage (D:GridUnitLayout) : Prop :=
    ∀ z∈D.nodes,∀ d∈tileDirs (D.tile z).1,∃ e∈D.edges,
      EdgeAtStart e z (rotateDir (D.tile z).2 d)∨EdgeAtEnd e z (rotateDir (D.tile z).2 d)
theorem mapped_pathEdges (l:List XY) (f:XY→XY) (a:XY×XY) (ha:a∈pathEdges l) :
    (f a.1,f a.2)∈pathEdges (l.map f) := by
  obtain ⟨i,hi,rfl⟩:=(pathEdges_mem _ _).mp ha
  exact (pathEdges_mem _ _).mpr ⟨i,by simpa using hi,by simp⟩
theorem rayPair_start_lift (D:GridUnitLayout) (e:XY×Bool×Bool) (z:XY) (d:RayDir) (p q:XY) (s:Nat)
    (he:EdgeAtStart e z (rotateDir (D.tile z).2 d)) (hs:2≤s) (ht:s+1≤12)
    (hp:tileLocal z (D.tile z).2 p=rayPoint d s) (hq:tileLocal z (D.tile z).2 q=rayPoint d (s+1)) :
    (p,q)∈pathEdges (edgePath e) := by
  have h1:=corridor_start_chart e.1.1 e.1.2 e.2.1 s hs
  have h2:=corridor_start_chart e.1.1 e.1.2 e.2.1 (s+1) (by omega)
  have hz:(e.1.1,e.1.2)=z:=he.1.symm
  rw [hz,←he.2] at h1 h2
  have hp':p=corridorAt e.1.1 e.1.2 e.2.1 (s-2,1):=tileLocal_inj _ _ _ _ (hp.trans (tileLocal_ray _ _ _ _ _ h1).symm)
  have hq':q=corridorAt e.1.1 e.1.2 e.2.1 (s+1-2,1):=tileLocal_inj _ _ _ _ (hq.trans (tileLocal_ray _ _ _ _ _ h2).symm)
  rw [hp',hq',show s+1-2=s-2+1 by omega]
  exact mapped_pathEdges _ _ _ (fixedCorridor_endEdges e.2.2 (s-2) (by omega) (Or.inl (by omega)))
theorem rayPair_end_lift (D:GridUnitLayout) (e:XY×Bool×Bool) (z:XY) (d:RayDir) (p q:XY) (s:Nat)
    (he:EdgeAtEnd e z (rotateDir (D.tile z).2 d)) (hs:2≤s) (ht:s+1≤12)
    (hp:tileLocal z (D.tile z).2 p=rayPoint d s) (hq:tileLocal z (D.tile z).2 q=rayPoint d (s+1)) :
    (q,p)∈pathEdges (edgePath e) := by
  have h1:=corridor_end_chart e.1.1 e.1.2 e.2.1 s (by omega)
  have h2:=corridor_end_chart e.1.1 e.1.2 e.2.1 (s+1) (by omega)
  rw [←he.1,←he.2] at h1 h2
  have hp':p=corridorAt e.1.1 e.1.2 e.2.1 (98-s,1):=tileLocal_inj _ _ _ _ (hp.trans (tileLocal_ray _ _ _ _ _ h1).symm)
  have hq':q=corridorAt e.1.1 e.1.2 e.2.1 (98-(s+1),1):=tileLocal_inj _ _ _ _ (hq.trans (tileLocal_ray _ _ _ _ _ h2).symm)
  rw [hp',hq',show 98-s=98-(s+1)+1 by omega]
  exact mapped_pathEdges _ _ _ (fixedCorridor_endEdges e.2.2 (98-(s+1)) (by omega) (Or.inr (by omega)))
theorem starLink_lift (D:GridUnitLayout) (hc:PortCoverage D) (z p q:XY) (hz:z∈D.nodes)
    (h:starLink (tileDirs (D.tile z).1) (fun _=>12) (tileLocal z (D.tile z).2 p) (tileLocal z (D.tile z).2 q)) :
    ∃ e∈D.edges,(p,q)∈pathEdges (edgePath e)∨(q,p)∈pathEdges (edgePath e) := by
  have go:∀ d∈tileDirs (D.tile z).1,∀ s,2≤s→s+1≤12→
      tileLocal z (D.tile z).2 p=rayPoint d s→tileLocal z (D.tile z).2 q=rayPoint d (s+1)→
      ∃ e∈D.edges,(p,q)∈pathEdges (edgePath e)∨(q,p)∈pathEdges (edgePath e):=by
    intro d hd s hs ht hp hq
    obtain ⟨e,he,h1|h1⟩:=hc z hz d hd
    · exact ⟨e,he,Or.inl (rayPair_start_lift D e z d p q s h1 hs ht hp hq)⟩
    · exact ⟨e,he,Or.inr (rayPair_end_lift D e z d p q s h1 hs ht hp hq)⟩
  rcases h with ⟨d,hd,_,hp,hq⟩|⟨d,hd,s,hs,ht,hp,hq⟩
  · exact go d hd 2 (by omega) (by omega) (hp.trans (rayPort_at_two d)) hq
  · exact go d hd s (by omega) ht hp hq
#print axioms starLink_lift
end ParityKS

namespace ParityKS
def IntendedEdge (D:GridUnitLayout) (p q:XY) : Prop :=
    (∃ z∈D.nodes,∃ a∈tileWires (D.tile z).1,
      p=tileAt z (D.tile z).2 a.1∧q=tileAt z (D.tile z).2 a.2)∨
    (∃ e∈D.edges,(p,q)∈pathEdges (edgePath e))
theorem layout_nearPair (D:GridUnitLayout) (hcover:PortCoverage D) (z p q:XY)
    (hp:p∈D.active) (hq:q∈D.active) (h1:nearXY 12 p (100*z.1,100*z.2)) (h2:nearXY 12 q (100*z.1,100*z.2))
    (hn:p≠q) (hc:closeXY p q) (hs:D.sameFactor p q=false) :
    IntendedEdge D p q∨IntendedEdge D q p := by
  have hz:=layout_near_vertex_node D z p hp h1
  let R:=tileLocal z (D.tile z).2
  have hne:R p≠R q:=fun he=>hn (tileLocal_inj _ _ _ _ he)
  have hclose:iClose (R p) (R q):=(tileLocal_close _ _ _ _).mpr hc
  rcases tile_star_pairs _ _ _ _ (layout_near_star D z p hp h1) (layout_near_star D z q hq h2) hne hclose with h|h|h
  · obtain ⟨a,ha,b,hb,hpa,hqb⟩:=h
    have hp':p=tileAt z (D.tile z).2 a:=tileLocal_inj _ _ _ _ (hpa.trans (tileLocal_of_tile _ _ _ _ (D.nodesGood z hz) ha).symm)
    have hq':q=tileAt z (D.tile z).2 b:=tileLocal_inj _ _ _ _ (hqb.trans (tileLocal_of_tile _ _ _ _ (D.nodesGood z hz) hb).symm)
    by_cases hk:(D.tile z).1=.factor
    · have hm:z∈D.factorNodes:=List.mem_filter.mpr ⟨hz,by simp [hk]⟩
      have hpa':p∈D.tileSites z:=List.mem_map.mpr ⟨a,ha,hp'.symm⟩
      have hqb':q∈D.tileSites z:=List.mem_map.mpr ⟨b,hb,hq'.symm⟩
      have hh:=(sameFactor_iff D p q).mpr ⟨z,hm,hpa',hqb'⟩
      simp [hs] at hh
    · have he:a≠b:=fun e=>hn (hp'.trans (by rw [e,hq']))
      change iClose (tileLocal z (D.tile z).2 p) (tileLocal z (D.tile z).2 q) at hclose
      rw [hpa,hqb] at hclose
      rcases (tile_internal_pair _ hk a b ha hb he).mp hclose with hh|hh
      · exact Or.inl (Or.inl ⟨z,hz,(a,b),hh,hp',hq'⟩)
      · exact Or.inr (Or.inl ⟨z,hz,(b,a),hh,hq',hp'⟩)
  · obtain ⟨e,he,hw|hw⟩:=starLink_lift D hcover z p q hz h
    · exact Or.inl (Or.inr ⟨e,he,hw⟩)
    · exact Or.inr (Or.inr ⟨e,he,hw⟩)
  · obtain ⟨e,he,hw|hw⟩:=starLink_lift D hcover z q p hz h
    · exact Or.inr (Or.inr ⟨e,he,hw⟩)
    · exact Or.inl (Or.inr ⟨e,he,hw⟩)
theorem corridor_pair_intended (D:GridUnitLayout) (e:XY×Bool×Bool) (he:e∈D.edges)
    (p q:XY) (hp:p∈D.edgeSites e) (hq:q∈D.edgeSites e) (hn:p≠q) (hc:closeXY p q) :
    IntendedEdge D p q∨IntendedEdge D q p := by
  obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hp
  obtain ⟨b,hb,rfl⟩:=List.mem_map.mp hq
  have ha':=(List.mem_filter.mp ha).1
  have hb':=(List.mem_filter.mp hb).1
  have h1:=(fixedCorridor_bounds _ _ ha').2.1
  have h2:=(fixedCorridor_bounds _ _ hb').2.1
  have hne:a≠b:=fun h=>hn (congrArg _ h)
  have hclose:=(corridorAt_close _ _ _ _ _ h1 h2).mp hc
  rcases pathEdges_close _ (fixedCorridor_interface e.2.2).1 a b ha' hb' hne hclose with h|h
  · exact Or.inl (Or.inr ⟨e,he,mapped_pathEdges _ _ _ h⟩)
  · exact Or.inr (Or.inr ⟨e,he,mapped_pathEdges _ _ _ h⟩)
theorem canonicalWire_intended (D:GridUnitLayout) (hcover:PortCoverage D) (p q:XY) (ha:(p,q)∈D.closeWires) :
    IntendedEdge D p q∨IntendedEdge D q p := by
  obtain ⟨hp,hq,hn,hc,hs⟩:=(closeWires_mem _ _ _).mp ha
  obtain ⟨a,ha'⟩:=layout_owner D p hp
  obtain ⟨b,hb'⟩:=layout_owner D q hq
  by_cases hab:a=b
  · subst b
    cases a with
    | node x y=>
      exact layout_nearPair D hcover (x,y) p q hp hq (nearXY_mono 2 12 _ _ (by omega) (tile_site_near2 D _ _ ha'.1 ha'.2))
        (nearXY_mono 2 12 _ _ (by omega) (tile_site_near2 D _ _ hb'.1 hb'.2)) hn hc hs
    | east x y=>
      obtain ⟨ap,hep,hsp⟩:=ha'
      obtain ⟨aq,heq,hsq⟩:=hb'
      have he:=edge_unique D (x,y) false ap aq hep heq
      subst aq
      exact corridor_pair_intended D ((x,y),false,ap) hep p q hsp hsq hn hc
    | north x y=>
      obtain ⟨ap,hep,hsp⟩:=ha'
      obtain ⟨aq,heq,hsq⟩:=hb'
      have he:=edge_unique D (x,y) true ap aq hep heq
      subst aq
      exact corridor_pair_intended D ((x,y),true,ap) hep p q hsp hsq hn hc
  · have hpa:=layout_owner_near D a p ha'
    have hqb:=layout_owner_near D b q hb'
    obtain ⟨z,hz,hz'⟩:=rect_not_disjoint _ _ (unitRect_valid a) (unitRect_valid b) p q hpa hqb hc
    have hu:∀ u,(unitRect a).contains u→(unitRect b).contains u→u=z:=by
      intro u h1 h2
      exact unitRect_singleton a b hab u z ⟨h1,h2⟩ ⟨hz,hz'⟩
    obtain ⟨h1,h2⟩:=singleton_owner_close _ _ z p q ⟨hz,hz'⟩ hu hpa hqb hc
    exact layout_nearPair D hcover z p q hp hq (nearXY_mono 11 12 _ _ (by omega) h1) (nearXY_mono 11 12 _ _ (by omega) h2) hn hc hs
#print axioms canonicalWire_intended
end ParityKS

namespace ParityKS
theorem centerLocal_inj (z p q:XY) (h:centerLocal z p=centerLocal z q) : p=q := by
  simp [centerLocal,Prod.mk.injEq] at h
  apply Prod.ext <;> omega
theorem edgePath_induced (e:XY×Bool×Bool) : InducedWire (edgePath e) := by
  let l:=fixedCorridor e.2.2
  let f:=corridorAt e.1.1 e.1.2 e.2.1
  have h:InducedWire l:=(fixedCorridor_interface _).1
  have hb:∀ p∈l,1≤p.2:=fun p hp=>(fixedCorridor_bounds _ _ hp).2.1
  change InducedWire (l.map f)
  refine ⟨?_,?_⟩
  · change List.Pairwise (fun a b=>a≠b) _
    rw [List.pairwise_map]
    exact h.1.imp_of_mem (fun ha hb' hn he=>hn (corridorAt_inj _ _ _ _ _ (hb _ ha) (hb _ hb') he))
  · intro i j hi hj hij
    have hi':i<l.length:=by simpa using hi
    have hj':j<l.length:=by simpa using hj
    rw [List.getElem_map,List.getElem_map,corridorAt_close _ _ _ _ _ (hb _ (List.getElem_mem hi')) (hb _ (List.getElem_mem hj'))]
    exact h.2 i j hi' hj' hij
theorem tileSites_disjoint (D:GridUnitLayout) (z w p:XY) (hz:z∈D.nodes) (hw:w∈D.nodes) (hne:z≠w)
    (hp:p∈D.tileSites z) (hq:p∈D.tileSites w) : False := by
  have h1:=tile_site_near2 D z p hz hp
  have h2:=tile_site_near2 D w p hw hq
  unfold nearXY at *
  apply hne
  apply Prod.ext <;> omega
theorem edgeStart_port (D:GridUnitLayout) (e:XY×Bool×Bool) (he:e∈D.edges) :
    corridorAt e.1.1 e.1.2 e.2.1 (0,1)∈D.tileSites e.1 := by
  let z:=e.1
  obtain ⟨d,hd,hd'⟩:=List.mem_map.mp (D.dirStart e he)
  have hp:=tile_port (D.tile z).1 d hd
  have he1:=tileAt_center _ z (D.tile z).2 (rayPort d) (D.nodesGood z (D.edgeStart e he)) hp
  rw [rayPort_at_two,rotateI_ray] at he1
  have he2:=corridor_start_chart e.1.1 e.1.2 e.2.1 2 (by omega)
  have hz:(e.1.1,e.1.2)=z:=rfl
  rw [hz,←hd'] at he2
  have hh:centerLocal z (corridorAt e.1.1 e.1.2 e.2.1 (0,1))=centerLocal z (tileAt z (D.tile z).2 (rayPort d)):=by
    exact he2.trans he1.symm
  exact List.mem_map.mpr ⟨rayPort d,hp,centerLocal_inj _ _ _ hh.symm⟩
theorem edgeEnd_port (D:GridUnitLayout) (e:XY×Bool×Bool) (he:e∈D.edges) :
    corridorAt e.1.1 e.1.2 e.2.1 (96,1)∈
      D.tileSites (if e.2.1 then (e.1.1,e.1.2+1) else (e.1.1+1,e.1.2)) := by
  let z:=if e.2.1 then (e.1.1,e.1.2+1) else (e.1.1+1,e.1.2)
  obtain ⟨d,hd,hd'⟩:=List.mem_map.mp (D.dirEnd e he)
  have hp:=tile_port (D.tile z).1 d hd
  have he1:=tileAt_center _ z (D.tile z).2 (rayPort d) (D.nodesGood z (D.edgeEnd e he)) hp
  rw [rayPort_at_two,rotateI_ray] at he1
  have he2:=corridor_end_chart e.1.1 e.1.2 e.2.1 2 (by omega)
  change rotateDir (D.tile z).2 d=(if e.2.1 then .west else .north) at hd'
  change centerLocal z (corridorAt e.1.1 e.1.2 e.2.1 (96,1))=rayPoint (if e.2.1 then .west else .north) 2 at he2
  rw [←hd'] at he2
  exact List.mem_map.mpr ⟨rayPort d,hp,centerLocal_inj _ _ _ (he1.trans he2.symm)⟩
theorem edgePath_active (D:GridUnitLayout) (e:XY×Bool×Bool) (he:e∈D.edges) (p:XY) (hp:p∈edgePath e) :
    p∈D.active := by
  obtain ⟨q,hq,rfl⟩:=List.mem_map.mp hp
  rcases (fixedCorridor_interior _ _).mp hq with rfl|rfl|hi
  · exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨e.1,D.edgeStart e he,edgeStart_port D e he⟩)
  · exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨_,D.edgeEnd e he,edgeEnd_port D e he⟩)
  · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨e,he,List.mem_map.mpr ⟨q,hi,rfl⟩⟩)
theorem pathEdges_endpoints (l:List XY) (a:XY×XY) (h:a∈pathEdges l) : a.1∈l∧a.2∈l := by
  obtain ⟨i,hi,rfl⟩:=(pathEdges_mem _ _).mp h
  exact ⟨List.getElem_mem _,List.getElem_mem _⟩
#print axioms edgePath_induced
#print axioms edgePath_active
end ParityKS

namespace ParityKS
theorem edgePath_tile_endpoint_only (D:GridUnitLayout) (e:XY×Bool×Bool) (z u:XY)
    (hz:z∈D.nodes) (hu:u∈fixedCorridor e.2.2)
    (h:corridorAt e.1.1 e.1.2 e.2.1 u∈D.tileSites z) :
    u=(0,1)∨u=(96,1) := by
  rcases (fixedCorridor_interior _ _).mp hu with h0|h1|hi
  · exact Or.inl h0
  · exact Or.inr h1
  · exact False.elim (node_edge_disjoint D z e _ hz h (List.mem_map.mpr ⟨u,hi,rfl⟩))
theorem edgePath_noSameFactor (D:GridUnitLayout) (e:XY×Bool×Bool) (p q:XY)
    (he:(p,q)∈pathEdges (edgePath e)) : D.sameFactor p q=false := by
  by_cases h:D.sameFactor p q=true
  · obtain ⟨z,hz,hp,hq⟩:=(sameFactor_iff _ _ _).mp h
    have hz':z∈D.nodes:=(List.mem_filter.mp hz).1
    have ⟨hn,hclose⟩:=pathEdges_valid _ (edgePath_induced e) (p,q) he
    obtain ⟨ha,hb⟩:=pathEdges_endpoints _ (p,q) he
    obtain ⟨a,ha',rfl⟩:=List.mem_map.mp ha
    obtain ⟨b,hb',rfl⟩:=List.mem_map.mp hb
    have h1:=edgePath_tile_endpoint_only D e z a hz' ha' hp
    have h2:=edgePath_tile_endpoint_only D e z b hz' hb' hq
    have h3:=(corridorAt_close _ _ _ _ _ (fixedCorridor_bounds _ _ ha').2.1 (fixedCorridor_bounds _ _ hb').2.1).mp hclose
    rcases h1 with rfl|rfl <;> rcases h2 with rfl|rfl <;> simp_all [closeXY]
  · simpa using h
theorem tileInternal_noSameFactor (D:GridUnitLayout) (z:XY) (a:XY×XY) (hz:z∈D.nodes)
    (ha:a∈tileWires (D.tile z).1) :
    D.sameFactor (tileAt z (D.tile z).2 a.1) (tileAt z (D.tile z).2 a.2)=false := by
  by_cases h:D.sameFactor (tileAt z (D.tile z).2 a.1) (tileAt z (D.tile z).2 a.2)=true
  · obtain ⟨w,hw,hp,hq⟩:=(sameFactor_iff _ _ _).mp h
    have hw':w∈D.nodes:=(List.mem_filter.mp hw).1
    have ha':a.1∈tilePoints (D.tile z).1:=(tile_wire_valid _ _ ha).1
    have hq':tileAt z (D.tile z).2 a.1∈D.tileSites z:=List.mem_map.mpr ⟨a.1,ha',rfl⟩
    by_cases he:z=w
    · subst w
      have hk:(D.tile z).1=.factor:=of_decide_eq_true (List.mem_filter.mp hw).2
      simp [hk,tileWires] at ha
    · exact False.elim (tileSites_disjoint D z w _ hz hw' he hq' hp)
  · simpa using h
theorem intended_canonicalWire (D:GridUnitLayout) (p q:XY) (h:IntendedEdge D p q) :
    (p,q)∈D.closeWires∧(q,p)∈D.closeWires := by
  have go:∀ p q,p∈D.active→q∈D.active→p≠q→closeXY p q→D.sameFactor p q=false→
      (p,q)∈D.closeWires∧(q,p)∈D.closeWires:=by
    intro p q hp hq hn hc hs
    have hsr:D.sameFactor q p=false:=by
      by_cases he:D.sameFactor q p=true
      · obtain ⟨z,hz,hq,hp⟩:=(sameFactor_iff _ _ _).mp he
        have h:=(sameFactor_iff D p q).mpr ⟨z,hz,hp,hq⟩
        simp [hs] at h
      · simpa using he
    exact ⟨(closeWires_mem _ _ _).mpr ⟨hp,hq,hn,hc,hs⟩,
       (closeWires_mem _ _ _).mpr ⟨hq,hp,Ne.symm hn,close_symm _ _ hc,hsr⟩⟩
  rcases h with ⟨z,hz,a,ha,rfl,rfl⟩|⟨e,he,hp⟩
  · obtain ⟨ha1,ha2,han,hac⟩:=tile_wire_valid _ _ ha
    have h1:tileAt z (D.tile z).2 a.1∈D.active:=
      List.mem_append_left _ (List.mem_flatMap.mpr ⟨z,hz,List.mem_map.mpr ⟨a.1,ha1,rfl⟩⟩)
    have h2:tileAt z (D.tile z).2 a.2∈D.active:=
      List.mem_append_left _ (List.mem_flatMap.mpr ⟨z,hz,List.mem_map.mpr ⟨a.2,ha2,rfl⟩⟩)
    have he':tileAt z (D.tile z).2 a.1≠tileAt z (D.tile z).2 a.2:=by
      intro h
      have hh:=congrArg (tileLocal z (D.tile z).2) h
      rw [tileLocal_of_tile _ _ _ _ (D.nodesGood z hz) ha1,tileLocal_of_tile _ _ _ _ (D.nodesGood z hz) ha2] at hh
      apply han; simp [asIXY,Prod.mk.injEq] at hh; apply Prod.ext <;> omega
    have hc:closeXY (tileAt z (D.tile z).2 a.1) (tileAt z (D.tile z).2 a.2):=by
      apply (tileLocal_close z (D.tile z).2 _ _).mp
      rw [tileLocal_of_tile _ _ _ _ (D.nodesGood z hz) ha1,tileLocal_of_tile _ _ _ _ (D.nodesGood z hz) ha2]
      exact hac
    exact go _ _ h1 h2 he' hc (tileInternal_noSameFactor D z a hz ha)
  · obtain ⟨h1,h2⟩:=pathEdges_endpoints _ (p,q) hp
    obtain ⟨h3,h4⟩:=pathEdges_valid _ (edgePath_induced e) (p,q) hp
    exact go p q (edgePath_active D e he p h1) (edgePath_active D e he q h2) h3 h4 (edgePath_noSameFactor D e p q hp)
theorem canonicalWire_exact (D:GridUnitLayout) (hc:PortCoverage D) (p q:XY) :
    (p,q)∈D.closeWires↔IntendedEdge D p q∨IntendedEdge D q p := by
  constructor
  · exact canonicalWire_intended D hc p q
  · intro h
    rcases h with h|h
    · exact (intended_canonicalWire _ _ _ h).1
    · exact (intended_canonicalWire _ _ _ h).2
#print axioms canonicalWire_exact
end ParityKS

namespace ParityKS
inductive WireWalk (wires:List (XY×XY)) : XY→XY→Prop where
  | refl (p:XY) : WireWalk wires p p
  | step {p q t:XY} : WireWalk wires p q→(q,t)∈wires→WireWalk wires p t
theorem wireWalk_trans (wires:List (XY×XY)) (p q t:XY)
    (h1:WireWalk wires p q) (h2:WireWalk wires q t) : WireWalk wires p t := by
  induction h2 with
  | refl=>exact h1
  | step h he ih=>exact .step ih he
theorem wireWalk_list (wires:List (XY×XY)) (p q:XY) (h:WireWalk wires p q) :
    ∃ l:List XY,l.head?=some p∧l.getLast?=some q∧
      ∀ a∈adjacentPairs l,∃ b∈wires,a=[b.1,b.2] := by
  induction h with
  | refl=>exact ⟨[p],rfl,rfl,by simp [adjacentPairs]⟩
  | @step q t h he ih=>
    obtain ⟨l,hhead,hlast,hwire⟩:=ih
    refine ⟨l++[t],?_,by simp,?_⟩
    · rw [List.head?_append,hhead]; rfl
    · rw [adjacentPairs_append_one l t q hlast]
      intro a ha
      rcases List.mem_append.mp ha with ha|ha
      · exact hwire a ha
      · simp at ha
        exact ⟨(q,t),he,ha⟩
theorem wireWalk_parity (wires:List (XY×XY)) (R:XY→Ref)
    (hw:∀ a∈wires,(R a.1).root=(R a.2).root∧(R a.1).neg= !(R a.2).neg)
    (p q:XY) (h:WireWalk wires p q) (hn:(R p).neg=false) :
    ∃ l:List XY,l.head?=some p∧l.getLast?=some q∧
      (R q).neg=decide ((l.length-1)%2≠0) ∧
      ∀ a∈adjacentPairs l,∃ b∈wires,a=[b.1,b.2] := by
  induction h with
  | refl=>exact ⟨[p],rfl,rfl,by simp [hn],by simp [adjacentPairs]⟩
  | @step q t h he ih=>
    obtain ⟨l,hhead,hlast,hneg,hwire⟩:=ih
    have hl:l.length>0:=by cases l <;> simp_all
    have hh:=(hw (q,t) he).2
    refine ⟨l++[t],?_,by simp,?_,?_⟩
    · rw [List.head?_append,hhead]; rfl
    · simp
      rw [hneg] at hh
      by_cases h1:(l.length-1)%2=0 <;> by_cases h2:l.length%2=0 <;> simp_all <;> omega
    · rw [adjacentPairs_append_one l t q hlast]
      intro a ha
      rcases List.mem_append.mp ha with ha|ha
      · exact hwire a ha
      · simp at ha
        exact ⟨(q,t),he,ha⟩
theorem wireWalk_refValid (P:Nat→Nat→Bool) (R:XY→Ref) (ports:List (List Nat)) (place:Nat→XY→XY) (wires:List (XY×XY))
    (hw:∀ a∈wires,(R a.1).root=(R a.2).root∧(R a.1).neg= !(R a.2).neg)
    (hroot:∀ p,P p.1 p.2=true→(R (R p).root).neg=false)
    (hwalk:∀ p,P p.1 p.2=true→WireWalk wires (R p).root p) :
    RefValid P R (assembledRoster ports place wires) := by
  intro i j hp
  let p:XY:=(i,j)
  obtain ⟨l,hhead,hlast,hneg,hwire⟩:=wireWalk_parity wires R hw (R p).root p (hwalk p hp) (hroot p hp)
  have hpos:0<l.length:=by cases l <;> simp_all
  have hk:l.length-1<l.length:=by omega
  rw [List.head?_eq_getElem?,List.getElem?_eq_getElem hpos,Option.some.injEq] at hhead
  rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem hk,Option.some.injEq] at hlast
  refine ⟨l,l.length-1,hk,hhead,hlast,hneg,?_⟩
  intro a ha
  obtain ⟨b,hb,rfl⟩:=hwire a ha
  exact (assembled_mem _ _ _ _).mpr (Or.inl ⟨b,hb,rfl⟩)
#print axioms wireWalk_refValid
end ParityKS

namespace ParityKS
def tileBit (k:TileType) (p:XY) : Bool :=
    match k with
    | .equality => decide (p=(2,2)∨p=(2,4))
    | .straight => decide (p.1%2=0)
    | .bend => decide (p=(2,3)∨p=(3,5))
    | _=>false
theorem tileBit_wire (k:TileType) (a:XY×XY) (ha:a∈tileWires k) :
    tileBit k a.1= !(tileBit k a.2) := by
  have hh:(tileWires k).all (fun a=>decide (tileBit k a.1= !(tileBit k a.2)))=true:=by cases k <;> decide
  exact of_decide_eq_true (List.all_eq_true.mp hh a ha)
def pathBit (l:List XY) (b:Bool) (p:XY) : Bool := b ^^ decide (l.idxOf p%2≠0)
theorem pathBit_edge (l:List XY) (h:InducedWire l) (b:Bool) (a:XY×XY) (ha:a∈pathEdges l) :
    pathBit l b a.1= !(pathBit l b a.2) := by
  obtain ⟨i,hi,rfl⟩:=(pathEdges_mem _ _).mp ha
  unfold pathBit
  simp only [h.1.idxOf_getElem i (by omega),h.1.idxOf_getElem (i+1) hi]
  cases b <;> by_cases h1:i%2=0 <;> by_cases h2:(i+1)%2=0 <;> simp_all <;> omega
set_option maxRecDepth 100000 in
theorem fixedCorridor_headBit (odd b:Bool) : pathBit (fixedCorridor odd) b (0,1)=b := by
  cases odd <;> cases b <;> decide
set_option maxRecDepth 100000 in
theorem fixedCorridor_tailBit (odd b:Bool) : pathBit (fixedCorridor odd) b (96,1)=(b^^odd) := by
  cases odd <;> cases b <;> decide
theorem corridor_parity_choice (x y:Bool) : ∃ odd:Bool,
    pathBit (fixedCorridor odd) x (0,1)=x ∧ pathBit (fixedCorridor odd) x (96,1)=y := by
  refine ⟨x^^y, fixedCorridor_headBit _ _,?_⟩
  rw [fixedCorridor_tailBit]
  cases x <;> cases y <;> decide
#print axioms tileBit_wire
#print axioms pathBit_edge
#print axioms corridor_parity_choice
end ParityKS

namespace ParityKS
theorem path_walk_prefix (wires:List (XY×XY)) (l:List XY) (h:∀ a∈pathEdges l,a∈wires)
    (i:Nat) (hi:i<l.length) :
    WireWalk wires (l[0]'(by omega)) l[i] := by
  induction i with
  | zero=>exact .refl _
  | succ i ih=>
    have hi':i<l.length:=by omega
    exact .step (ih hi') (h (l[i],l[i+1]) ((pathEdges_mem _ _).mpr ⟨i,hi,rfl⟩))
theorem path_walk_from_head (wires:List (XY×XY)) (l:List XY) (h:∀ a∈pathEdges l,a∈wires)
    (p q:XY) (hp:l.head?=some p) (hq:q∈l) :
    WireWalk wires p q := by
  obtain ⟨i,hi,rfl⟩:=List.getElem_of_mem hq
  rw [List.head?_eq_getElem?,List.getElem?_eq_getElem (by omega),Option.some.injEq] at hp
  rw [←hp]
  exact path_walk_prefix _ _ h i hi
theorem edgePath_head (e:XY×Bool×Bool) :
    (edgePath e).head?=some (corridorAt e.1.1 e.1.2 e.2.1 (0,1)) := by
  unfold edgePath
  rw [List.head?_map,(fixedCorridor_interface _).2.1]
  rfl
theorem edgePath_tail (e:XY×Bool×Bool) :
    (edgePath e).getLast?=some (corridorAt e.1.1 e.1.2 e.2.1 (96,1)) := by
  unfold edgePath
  rw [List.getLast?_map,(fixedCorridor_interface _).2.2.1]
  rfl
theorem edgePath_walk (D:GridUnitLayout) (e:XY×Bool×Bool) (he:e∈D.edges) (p:XY) (hp:p∈edgePath e) :
    WireWalk D.closeWires (corridorAt e.1.1 e.1.2 e.2.1 (0,1)) p := by
  apply path_walk_from_head _ _ _ _ _ (edgePath_head e) hp
  intro a ha
  exact (intended_canonicalWire D a.1 a.2 (Or.inr ⟨e,he,ha⟩)).1
theorem edgePath_connect (D:GridUnitLayout) (e:XY×Bool×Bool) (he:e∈D.edges) :
    WireWalk D.closeWires (corridorAt e.1.1 e.1.2 e.2.1 (0,1)) (corridorAt e.1.1 e.1.2 e.2.1 (96,1)) := by
  apply edgePath_walk D e he
  exact List.mem_of_getLast? (edgePath_tail e)
#print axioms edgePath_connect
end ParityKS

namespace ParityKS
theorem unitLayout_factorGeometry (D:GridUnitLayout) (v:Nat) (ports:List (List Nat)) (roots:List XY) (R:XY→Ref)
    (hl:ports.length=D.factorNodes.length) (hn:D.nodes.Nodup) (hc:PortCoverage D)
    (hr:roots.Nodup) (hlen:roots.length=v+6*ports.length)
    (hactive:∀ p∈roots,p∈D.active∧R p=⟨p,false⟩)
    (hroot:∀ p∈D.active,(R p).root∈roots)
    (hwalk:∀ p∈D.active,WireWalk D.closeWires (R p).root p)
    (hpc:∀ g:Nat,∀ hg:g<ports.length,ports[g].length=4)
    (hpb:∀ g:Nat,∀ hg:g<ports.length,∀ i∈ports[g],i<v)
    (href:∀ g:Nat,∀ hg:g<ports.length,∀ p∈gadgetF,
      let j:=(gadgetIndices v g ports[g])[gadgetF.idxOf p]?.getD 0
      R (D.factorPlace g p)=⟨roots[j]?.getD (0,0),false⟩)
    (hw:∀ p q,IntendedEdge D p q→(R p).root=(R q).root∧(R p).neg= !(R q).neg) :
    FactorGeometry (gadgetPar D.active) R roots (assembledRoster ports D.factorPlace D.closeWires)
      v ports D.factorPlace D.closeWires := by
  have hpair:=unitLayout_pairGeometry D ports hl hn
  have hw':∀ a∈D.closeWires,(R a.1).root=(R a.2).root∧(R a.1).neg= !(R a.2).neg:=by
    intro a ha
    rcases (canonicalWire_exact D hc a.1 a.2).mp ha with h|h
    · exact hw _ _ h
    · have hh:=hw _ _ h
      refine ⟨hh.1.symm,?_⟩
      rw [hh.2]
      simp
  apply factor_geometry_from_pairs _ _ _ _ _ _ _ hpair hr
  · intro p hp
    exact ⟨by simpa [gadgetPar] using (hactive p hp).1,(hactive p hp).2⟩
  · intro i j hp
    exact hroot (i,j) (by simpa [gadgetPar] using hp)
  · apply wireWalk_refValid _ _ _ _ _ hw'
    · intro p hp
      have hp':p∈D.active:=by simpa [gadgetPar] using hp
      rw [(hactive _ (hroot p hp')).2]
    · intro p hp
      exact hwalk p (by simpa [gadgetPar] using hp)
  · exact hlen
  · exact hpc
  · exact hpb
  · intro g hg p hp
    rw [hl] at hg
    have hm:D.factorPlace g p∈placed D.factorPlace g:=List.mem_map.mpr ⟨p,hp,rfl⟩
    rw [factorPlace_sites D g hg] at hm
    simpa [gadgetPar] using factorSite_active D _ _ (List.getElem_mem hg) hm
  · exact href
  · exact hw'
#print axioms unitLayout_factorGeometry
end ParityKS

namespace ParityKS
def edgeOwner (e:XY×Bool×Bool) : UnitOwner :=
    if e.2.1 then .north e.1.1 e.1.2 else .east e.1.1 e.1.2
def outgoingOwner (z:XY) (d:RayDir) : UnitOwner :=
    match d with
    | .north=>.east (z.1-1) z.2
    | .south=>.east z.1 z.2
    | .west=>.north z.1 (z.2-1)
    | .east=>.north z.1 z.2
theorem edge_owner_ray (D:GridUnitLayout) (e:XY×Bool×Bool) (z p:XY)
    (hp:p∈D.edgeSites e) (hn:nearXY 12 p (100*z.1,100*z.2)) :
    ∃ d s,3≤s∧edgeOwner e=outgoingOwner z d∧centerLocal z p=rayPoint d s := by
  obtain ⟨q,hq,rfl⟩:=List.mem_map.mp hp
  have hnear:=corridorAt_near e.1.1 e.1.2 e.2.1 e.2.2 q (List.mem_filter.mp hq).1
  have he:=near_vertex_owner _ z _ hnear hn
  rcases e with ⟨⟨x,y⟩,v,b⟩
  cases v
  · have he':z=(x,y)∨z=(x+1,y):=by simpa [unitRect_points,unitEnds] using he
    rcases he' with rfl|rfl
    · obtain ⟨hs,_,hr⟩:=corridorAt_startRay x y false b q hq hn
      exact ⟨.south,2+q.1,hs,rfl,hr⟩
    · obtain ⟨hs,_,hr⟩:=corridorAt_endRay x y false b q hq hn
      exact ⟨.north,98-q.1,hs,by simp [edgeOwner,outgoingOwner],hr⟩
  · have he':z=(x,y)∨z=(x,y+1):=by simpa [unitRect_points,unitEnds] using he
    rcases he' with rfl|rfl
    · obtain ⟨hs,_,hr⟩:=corridorAt_startRay x y true b q hq hn
      exact ⟨.east,2+q.1,hs,rfl,hr⟩
    · obtain ⟨hs,_,hr⟩:=corridorAt_endRay x y true b q hq hn
      exact ⟨.west,98-q.1,hs,by simp [edgeOwner,outgoingOwner],hr⟩
theorem edgeSites_unique (D:GridUnitLayout) (e f:XY×Bool×Bool) (he:e∈D.edges) (hf:f∈D.edges) (p:XY)
    (hp:p∈D.edgeSites e) (hq:p∈D.edgeSites f) : e=f := by
  by_cases ho:edgeOwner e=edgeOwner f
  · rcases e with ⟨⟨x,y⟩,v,b⟩
    rcases f with ⟨⟨u,w⟩,t,c⟩
    cases v <;> cases t <;> simp [edgeOwner] at ho
    · obtain ⟨rfl,rfl⟩:=ho
      rw [edge_unique D (x,y) false b c he hf]
    · obtain ⟨rfl,rfl⟩:=ho
      rw [edge_unique D (x,y) true b c he hf]
  · have h1:(unitRect (edgeOwner e)).nearScaled 100 10 p:=by
      obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hp
      exact corridorAt_near _ _ _ _ _ (List.mem_filter.mp ha).1
    have h2:(unitRect (edgeOwner f)).nearScaled 100 10 p:=by
      obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hq
      exact corridorAt_near _ _ _ _ _ (List.mem_filter.mp ha).1
    have hclose:closeXY p p:=by unfold closeXY; omega
    obtain ⟨z,hz,hz'⟩:=rect_not_disjoint _ _ (unitRect_valid _) (unitRect_valid _) p p h1 h2 hclose
    have hu:∀ u,(unitRect (edgeOwner e)).contains u→(unitRect (edgeOwner f)).contains u→u=z:=by
      intro u hu1 hu2
      exact unitRect_singleton _ _ ho u z ⟨hu1,hu2⟩ ⟨hz,hz'⟩
    obtain ⟨hnear,_⟩:=singleton_owner_close _ _ z p p ⟨hz,hz'⟩ hu h1 h2 hclose
    obtain ⟨d,s,hs,hd,hd'⟩:=edge_owner_ray D e z p hp (nearXY_mono 11 12 _ _ (by omega) hnear)
    obtain ⟨g,t,ht,hg,hg'⟩:=edge_owner_ray D f z p hq (nearXY_mono 11 12 _ _ (by omega) hnear)
    have hne:d≠g:=fun he=>ho (hd.trans (by rw [he,←hg]))
    have hc:iClose (rayPoint d s) (rayPoint g t):=by rw [←hd',←hg']; unfold iClose; omega
    exact False.elim (ray_separate d g s t hs ht hne hc)
#print axioms edgeSites_unique
end ParityKS

namespace ParityKS
def GridUnitLayout.skeletonSites (D:GridUnitLayout) : List XY := D.nodes.flatMap D.tileSites
def edgeStartPoint (e:XY×Bool×Bool) : XY := corridorAt e.1.1 e.1.2 e.2.1 (0,1)
def edgeEndPoint (e:XY×Bool×Bool) : XY := corridorAt e.1.1 e.1.2 e.2.1 (96,1)
def SkeletonEdge (D:GridUnitLayout) (p q:XY) : Prop :=
    (∃ z∈D.nodes,∃ a∈tileWires (D.tile z).1,
      p=tileAt z (D.tile z).2 a.1∧q=tileAt z (D.tile z).2 a.2)∨
    (∃ e∈D.edges,p=edgeStartPoint e∧q=edgeEndPoint e)
inductive SkeletonWalk (D:GridUnitLayout) : XY→XY→Prop where
  | refl (p:XY) : SkeletonWalk D p p
  | step {p q t:XY} : SkeletonWalk D p q→(SkeletonEdge D q t∨SkeletonEdge D t q)→SkeletonWalk D p t
theorem closeWires_symm (D:GridUnitLayout) (p q:XY) (h:(p,q)∈D.closeWires) :
    (q,p)∈D.closeWires := by
  obtain ⟨hp,hq,he,hc,hs⟩:=(closeWires_mem _ _ _).mp h
  have hsr:D.sameFactor q p=false:=by
    by_cases h:D.sameFactor q p=true
    · obtain ⟨z,hz,hq,hp⟩:=(sameFactor_iff _ _ _).mp h
      have hh:=(sameFactor_iff D p q).mpr ⟨z,hz,hp,hq⟩
      simp [hs] at hh
    · simpa using h
  exact (closeWires_mem _ _ _).mpr ⟨hq,hp,Ne.symm he,close_symm _ _ hc,hsr⟩
theorem closeWireWalk_symm (D:GridUnitLayout) (p q:XY) (h:WireWalk D.closeWires p q) : WireWalk D.closeWires q p := by
  induction h with
  | refl=>exact .refl _
  | @step a b ha hb ih=>
    exact wireWalk_trans _ b a p (.step (.refl b) (closeWires_symm D a b hb)) ih
theorem skeletonEdge_walk (D:GridUnitLayout) (p q:XY) (h:SkeletonEdge D p q) : WireWalk D.closeWires p q := by
  rcases h with h|⟨e,he,rfl,rfl⟩
  · exact .step (.refl p) (intended_canonicalWire _ _ _ (Or.inl h)).1
  · exact edgePath_connect D e he
theorem skeletonWalk_lift (D:GridUnitLayout) (p q:XY) (h:SkeletonWalk D p q) : WireWalk D.closeWires p q := by
  induction h with
  | refl=>exact .refl _
  | @step a b ha hb ih=>
    rcases hb with he|he
    · exact wireWalk_trans _ p a b ih (skeletonEdge_walk D a b he)
    · exact wireWalk_trans _ p a b ih (closeWireWalk_symm D b a (skeletonEdge_walk D b a he))
theorem edgeStart_skeleton (D:GridUnitLayout) (e:XY×Bool×Bool) (he:e∈D.edges) :
    edgeStartPoint e∈D.skeletonSites := List.mem_flatMap.mpr ⟨e.1,D.edgeStart e he,edgeStart_port D e he⟩
theorem edgeEnd_skeleton (D:GridUnitLayout) (e:XY×Bool×Bool) (he:e∈D.edges) :
    edgeEndPoint e∈D.skeletonSites := List.mem_flatMap.mpr ⟨_,D.edgeEnd e he,edgeEnd_port D e he⟩
theorem edgeInterior_not_skeleton (D:GridUnitLayout) (e:XY×Bool×Bool) (p:XY) (hp:p∈D.edgeSites e) :
    p∉D.skeletonSites := by
  intro h
  obtain ⟨z,hz,hp'⟩:=List.mem_flatMap.mp h
  exact node_edge_disjoint D z e p hz hp' hp
theorem skeleton_active (D:GridUnitLayout) (p:XY) (hp:p∈D.skeletonSites) : p∈D.active :=
  List.mem_append_left _ hp
noncomputable def extendRef (D:GridUnitLayout) (R0:XY→Ref) (p:XY) : Ref :=
  if p∈D.skeletonSites then R0 p
  else if h:∃ e∈D.edges,p∈D.edgeSites e then
    let e:=Classical.choose h
    let ref:=R0 (edgeStartPoint e)
    ⟨ref.root,pathBit (edgePath e) ref.neg p⟩
  else R0 p
theorem extendRef_skeleton (D:GridUnitLayout) (R0:XY→Ref) (p:XY) (hp:p∈D.skeletonSites) :
    extendRef D R0 p=R0 p := by simp [extendRef,hp]
theorem extendRef_interior (D:GridUnitLayout) (R0:XY→Ref) (e:XY×Bool×Bool) (he:e∈D.edges) (p:XY) (hp:p∈D.edgeSites e) :
    extendRef D R0 p=⟨(R0 (edgeStartPoint e)).root,pathBit (edgePath e) (R0 (edgeStartPoint e)).neg p⟩ := by
  classical
  unfold extendRef
  have hn:=edgeInterior_not_skeleton D e p hp
  have h:∃ f∈D.edges,p∈D.edgeSites f:=⟨e,he,hp⟩
  simp [hn,h]
  have he':Classical.choose h=e:=edgeSites_unique D _ _ (Classical.choose_spec h).1 he p (Classical.choose_spec h).2 hp
  rw [he']
  simp
#print axioms skeletonWalk_lift
#print axioms extendRef_interior
end ParityKS

namespace ParityKS
theorem edgePath_headBit (e:XY×Bool×Bool) (b:Bool) : pathBit (edgePath e) b (edgeStartPoint e)=b := by
  have hh:=edgePath_head e
  have hl:0<(edgePath e).length:=by cases h:edgePath e <;> simp_all
  rw [List.head?_eq_getElem?,List.getElem?_eq_getElem hl,Option.some.injEq] at hh
  change (edgePath e)[0] = edgeStartPoint e at hh
  rw [←hh,pathBit,(edgePath_induced e).1.idxOf_getElem 0 hl]
  simp
theorem edgePath_tailBit (e:XY×Bool×Bool) (b:Bool) : pathBit (edgePath e) b (edgeEndPoint e)=(b^^e.2.2) := by
  have hh:=edgePath_tail e
  have hl:0<(edgePath e).length:=by cases h:edgePath e <;> simp_all
  have hi:(edgePath e).length-1<(edgePath e).length:=by omega
  rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem hi,Option.some.injEq] at hh
  change (edgePath e)[(edgePath e).length-1] = edgeEndPoint e at hh
  rw [←hh,pathBit,(edgePath_induced e).1.idxOf_getElem _ hi]
  have hp:((edgePath e).length-1)%2=e.2.2.toNat:=by simpa [edgePath] using fixedCorridor_parity e.2.2
  rw [hp]
  cases e.2.2 <;> simp
def EndpointMatches (D:GridUnitLayout) (R0:XY→Ref) : Prop :=
  ∀ e∈D.edges,(R0 (edgeEndPoint e)).root=(R0 (edgeStartPoint e)).root∧
    (R0 (edgeEndPoint e)).neg=((R0 (edgeStartPoint e)).neg^^e.2.2)
theorem extendRef_edgePath (D:GridUnitLayout) (R0:XY→Ref) (hm:EndpointMatches D R0)
    (e:XY×Bool×Bool) (he:e∈D.edges) (p:XY) (hp:p∈edgePath e) :
    extendRef D R0 p=⟨(R0 (edgeStartPoint e)).root,pathBit (edgePath e) (R0 (edgeStartPoint e)).neg p⟩ := by
  obtain ⟨q,hq,rfl⟩:=List.mem_map.mp hp
  rcases (fixedCorridor_interior _ _).mp hq with rfl|rfl|hi
  · change extendRef D R0 (edgeStartPoint e)=⟨(R0 (edgeStartPoint e)).root,pathBit (edgePath e) (R0 (edgeStartPoint e)).neg (edgeStartPoint e)⟩
    rw [extendRef_skeleton _ _ _ (edgeStart_skeleton D e he),edgePath_headBit]
  · change extendRef D R0 (edgeEndPoint e)=⟨(R0 (edgeStartPoint e)).root,pathBit (edgePath e) (R0 (edgeStartPoint e)).neg (edgeEndPoint e)⟩
    rw [extendRef_skeleton _ _ _ (edgeEnd_skeleton D e he),edgePath_tailBit]
    have hh:=hm e he
    cases h:R0 (edgeEndPoint e) with
    | mk root neg=>rw [h] at hh; simp only at hh; rw [hh.1,hh.2]
  · exact extendRef_interior D R0 e he _ (List.mem_map.mpr ⟨q,hi,rfl⟩)
def SkeletonTileParity (D:GridUnitLayout) (R0:XY→Ref) : Prop :=
    ∀ z∈D.nodes,∀ a∈tileWires (D.tile z).1,
      let p:=tileAt z (D.tile z).2 a.1
      let q:=tileAt z (D.tile z).2 a.2
      (R0 p).root=(R0 q).root∧(R0 p).neg= !(R0 q).neg
theorem extendRef_intended_edge (D:GridUnitLayout) (R0:XY→Ref) (hm:EndpointMatches D R0)
    (ht:SkeletonTileParity D R0) (p q:XY) (h:IntendedEdge D p q) :
    (extendRef D R0 p).root=(extendRef D R0 q).root∧(extendRef D R0 p).neg= !(extendRef D R0 q).neg := by
  rcases h with ⟨z,hz,a,ha,rfl,rfl⟩|⟨e,he,hpq⟩
  · obtain ⟨h1,h2,_,_⟩:=tile_wire_valid _ _ ha
    have h1':tileAt z (D.tile z).2 a.1∈D.skeletonSites:=List.mem_flatMap.mpr ⟨z,hz,List.mem_map.mpr ⟨a.1,h1,rfl⟩⟩
    have h2':tileAt z (D.tile z).2 a.2∈D.skeletonSites:=List.mem_flatMap.mpr ⟨z,hz,List.mem_map.mpr ⟨a.2,h2,rfl⟩⟩
    rw [extendRef_skeleton _ _ _ h1',extendRef_skeleton _ _ _ h2']
    exact ht z hz a ha
  · obtain ⟨hp,hq⟩:=pathEdges_endpoints _ (p,q) hpq
    rw [extendRef_edgePath D R0 hm e he p hp,extendRef_edgePath D R0 hm e he q hq]
    exact ⟨rfl,pathBit_edge _ (edgePath_induced e) _ _ hpq⟩
#print axioms extendRef_intended_edge
end ParityKS

namespace ParityKS
theorem unitLayout_skeleton_factorGeometry (D:GridUnitLayout) (v:Nat) (ports:List (List Nat)) (roots:List XY) (R0:XY→Ref)
    (hl:ports.length=D.factorNodes.length) (hn:D.nodes.Nodup) (hc:PortCoverage D)
    (hr:roots.Nodup) (hlen:roots.length=v+6*ports.length)
    (hactive:∀ p∈roots,p∈D.skeletonSites∧R0 p=⟨p,false⟩)
    (hroot:∀ p∈D.skeletonSites,(R0 p).root∈roots)
    (hwalk:∀ p∈D.skeletonSites,SkeletonWalk D (R0 p).root p)
    (hm:EndpointMatches D R0) (ht:SkeletonTileParity D R0)
    (hpc:∀ g:Nat,∀ hg:g<ports.length,ports[g].length=4)
    (hpb:∀ g:Nat,∀ hg:g<ports.length,∀ i∈ports[g],i<v)
    (href:∀ g:Nat,∀ hg:g<ports.length,∀ p∈gadgetF,
      let j:=(gadgetIndices v g ports[g])[gadgetF.idxOf p]?.getD 0
      R0 (D.factorPlace g p)=⟨roots[j]?.getD (0,0),false⟩) :
    FactorGeometry (gadgetPar D.active) (extendRef D R0) roots (assembledRoster ports D.factorPlace D.closeWires)
      v ports D.factorPlace D.closeWires := by
  apply unitLayout_factorGeometry D v ports roots (extendRef D R0) hl hn hc hr hlen
  · intro p hp
    obtain ⟨h1,h2⟩:=hactive p hp
    exact ⟨skeleton_active D p h1,(extendRef_skeleton D R0 p h1).trans h2⟩
  · intro p hp
    rcases List.mem_append.mp hp with h|h
    · rw [extendRef_skeleton D R0 p h]
      exact hroot p h
    · obtain ⟨e,he,hp'⟩:=List.mem_flatMap.mp h
      rw [extendRef_interior D R0 e he p hp']
      exact hroot _ (edgeStart_skeleton D e he)
  · intro p hp
    rcases List.mem_append.mp hp with h|h
    · rw [extendRef_skeleton D R0 p h]
      exact skeletonWalk_lift D _ _ (hwalk _ h)
    · obtain ⟨e,he,hp'⟩:=List.mem_flatMap.mp h
      rw [extendRef_interior D R0 e he p hp']
      have h1:=skeletonWalk_lift D _ _ (hwalk _ (edgeStart_skeleton D e he))
      have hp'':p∈edgePath e:=by
        obtain ⟨q,hq,rfl⟩:=List.mem_map.mp hp'
        exact List.mem_map.mpr ⟨q,(List.mem_filter.mp hq).1,rfl⟩
      exact wireWalk_trans _ _ _ _ h1 (edgePath_walk D e he p hp'')
  · exact hpc
  · exact hpb
  · intro g hg p hp
    have hg':g<D.factorNodes.length:=by omega
    have hpa:D.factorPlace g p∈placed D.factorPlace g:=List.mem_map.mpr ⟨p,hp,rfl⟩
    rw [factorPlace_sites D g hg'] at hpa
    have hsk:D.factorPlace g p∈D.skeletonSites:=
      List.mem_flatMap.mpr ⟨D.factorNodes[g],(List.mem_filter.mp (List.getElem_mem hg')).1,hpa⟩
    rw [extendRef_skeleton _ _ _ hsk]
    exact href g hg p hp
  · exact extendRef_intended_edge D R0 hm ht
#print axioms unitLayout_skeleton_factorGeometry
end ParityKS

namespace ParityKS
abbrev SiteLoc := XY×XY
def validLoc (D:GridUnitLayout) (s:SiteLoc) : Prop :=
    s.1∈D.nodes∧s.2∈tilePoints (D.tile s.1).1
def locPoint (D:GridUnitLayout) (s:SiteLoc) : XY :=
    tileAt s.1 (D.tile s.1).2 s.2
def locBit (D:GridUnitLayout) (s:SiteLoc) : Bool :=
    tileBit (D.tile s.1).1 s.2
theorem locPoint_in_tile (D:GridUnitLayout) (s:SiteLoc) (h:validLoc D s) :
    locPoint D s∈D.tileSites s.1:=List.mem_map.mpr ⟨s.2,h.2,rfl⟩
theorem locPoint_skeleton (D:GridUnitLayout) (s:SiteLoc) (h:validLoc D s) :
    locPoint D s∈D.skeletonSites:=List.mem_flatMap.mpr ⟨s.1,h.1,locPoint_in_tile D s h⟩
theorem skeleton_loc (D:GridUnitLayout) (p:XY) (hp:p∈D.skeletonSites) :
    ∃ s,validLoc D s∧locPoint D s=p := by
  obtain ⟨z,hz,h⟩:=List.mem_flatMap.mp hp
  obtain ⟨q,hq,he⟩:=List.mem_map.mp h
  exact ⟨(z,q),⟨hz,hq⟩,he⟩
theorem locPoint_inj (D:GridUnitLayout) (s t:SiteLoc) (hs:validLoc D s) (ht:validLoc D t)
    (he:locPoint D s=locPoint D t) : s=t := by
  by_cases hn:s.1=t.1
  · rcases s with ⟨z,p⟩
    rcases t with ⟨w,q⟩
    change z=w at hn
    subst w
    have hh:=congrArg (tileLocal z (D.tile z).2) he
    change tileLocal z (D.tile z).2 (tileAt z (D.tile z).2 p)=
      tileLocal z (D.tile z).2 (tileAt z (D.tile z).2 q) at hh
    rw [tileLocal_of_tile _ _ _ _ (D.nodesGood z hs.1) hs.2,
        tileLocal_of_tile _ _ _ _ (D.nodesGood z ht.1) ht.2] at hh
    simp [asIXY,Prod.mk.injEq] at hh
    have hpq:p=q:=by apply Prod.ext <;> omega
    rw [hpq]
  · exact False.elim (tileSites_disjoint D s.1 t.1 (locPoint D s) hs.1 ht.1 hn
      (locPoint_in_tile D s hs) (he.symm ▸ locPoint_in_tile D t ht))
open Classical in
noncomputable def labelRef (D:GridUnitLayout) (label:SiteLoc→Nat) (roots:List SiteLoc) (p:XY) : Ref :=
  if h:∃ s,validLoc D s∧locPoint D s=p then
    let s:=Classical.choose h
    ⟨locPoint D (roots[label s]?.getD ((1,1),(3,3))),locBit D s⟩
  else ⟨(0,0),false⟩
theorem labelRef_loc (D:GridUnitLayout) (label:SiteLoc→Nat) (roots:List SiteLoc) (s:SiteLoc) (hs:validLoc D s) :
    labelRef D label roots (locPoint D s)=⟨locPoint D (roots[label s]?.getD ((1,1),(3,3))),locBit D s⟩ := by
  classical
  unfold labelRef
  have h:∃ t,validLoc D t∧locPoint D t=locPoint D s:=⟨s,hs,rfl⟩
  simp [h]
  have he:Classical.choose h=s:=locPoint_inj D _ _ (Classical.choose_spec h).1 hs (Classical.choose_spec h).2
  rw [he]
  simp
theorem rootPoints_nodup (D:GridUnitLayout) (roots:List SiteLoc) (hn:roots.Nodup) (hv:∀ s∈roots,validLoc D s) :
    (roots.map (locPoint D)).Nodup := by
  change List.Pairwise (fun a b=>a≠b) _
  rw [List.pairwise_map]
  exact hn.imp_of_mem (fun ha hb hn he=>hn (locPoint_inj D _ _ (hv _ ha) (hv _ hb) he))
theorem labelRef_root_mem (D:GridUnitLayout) (label:SiteLoc→Nat) (roots:List SiteLoc)
    (hb:∀ s,validLoc D s→label s<roots.length) (p:XY) (hp:p∈D.skeletonSites) :
    (labelRef D label roots p).root∈roots.map (locPoint D) := by
  obtain ⟨s,hs,rfl⟩:=skeleton_loc D p hp
  have hidx:=hb s hs
  rw [labelRef_loc D label roots s hs,List.getElem?_eq_getElem hidx]
  exact List.mem_map.mpr ⟨roots[label s],List.getElem_mem (hb s hs),rfl⟩
#print axioms locPoint_inj
#print axioms labelRef_loc
#print axioms labelRef_root_mem
end ParityKS

namespace ParityKS
def inverseDir (r:QuarterTurn) (d:RayDir) : RayDir := rotateDir (inverseTurn r) d
theorem rotateDir_inverse (r:QuarterTurn) (d:RayDir) : rotateDir r (inverseDir r d)=d := by cases r <;> cases d <;> rfl
theorem inverseDir_rotate (r:QuarterTurn) (d:RayDir) : inverseDir r (rotateDir r d)=d := by cases r <;> cases d <;> rfl
def edgeStartLoc (D:GridUnitLayout) (e:XY×Bool×Bool) : SiteLoc :=
    (e.1,rayPort (inverseDir (D.tile e.1).2 (if e.2.1 then .east else .south)))
def edgeEndLoc (D:GridUnitLayout) (e:XY×Bool×Bool) : SiteLoc :=
    let z:=if e.2.1 then (e.1.1,e.1.2+1) else (e.1.1+1,e.1.2)
    (z,rayPort (inverseDir (D.tile z).2 (if e.2.1 then .west else .north)))
theorem edgeStartLoc_valid (D:GridUnitLayout) (e:XY×Bool×Bool) (he:e∈D.edges) : validLoc D (edgeStartLoc D e) := by
  obtain ⟨d,hd,hd'⟩:=List.mem_map.mp (D.dirStart e he)
  have hh:inverseDir (D.tile e.1).2 (if e.2.1 then .east else .south)=d:=by rw [←hd',inverseDir_rotate]
  unfold validLoc edgeStartLoc
  exact ⟨D.edgeStart e he,by simpa [hh] using tile_port (D.tile e.1).1 d hd⟩
theorem edgeEndLoc_valid (D:GridUnitLayout) (e:XY×Bool×Bool) (he:e∈D.edges) : validLoc D (edgeEndLoc D e) := by
  let z:=if e.2.1 then (e.1.1,e.1.2+1) else (e.1.1+1,e.1.2)
  obtain ⟨d,hd,hd'⟩:=List.mem_map.mp (D.dirEnd e he)
  change rotateDir (D.tile z).2 d=(if e.2.1 then .west else .north) at hd'
  have hh:inverseDir (D.tile z).2 (if e.2.1 then .west else .north)=d:=by rw [←hd',inverseDir_rotate]
  change z∈D.nodes∧rayPort (inverseDir (D.tile z).2 (if e.2.1 then .west else .north))∈tilePoints (D.tile z).1
  exact ⟨D.edgeEnd e he,by rw [hh]; exact tile_port (D.tile z).1 d hd⟩
theorem edgeStartLoc_point (D:GridUnitLayout) (e:XY×Bool×Bool) (he:e∈D.edges) :
    locPoint D (edgeStartLoc D e)=edgeStartPoint e := by
  apply centerLocal_inj e.1
  have hv:=edgeStartLoc_valid D e he
  change centerLocal e.1 (tileAt e.1 (D.tile e.1).2 (edgeStartLoc D e).2)=centerLocal e.1 (edgeStartPoint e)
  rw [tileAt_center _ _ _ _ (D.nodesGood _ (D.edgeStart e he)) hv.2]
  unfold edgeStartLoc edgeStartPoint
  rw [rayPort_at_two,rotateI_ray,rotateDir_inverse]
  exact (corridor_start_chart e.1.1 e.1.2 e.2.1 2 (by omega)).symm
theorem edgeEndLoc_point (D:GridUnitLayout) (e:XY×Bool×Bool) (he:e∈D.edges) :
    locPoint D (edgeEndLoc D e)=edgeEndPoint e := by
  let z:=if e.2.1 then (e.1.1,e.1.2+1) else (e.1.1+1,e.1.2)
  apply centerLocal_inj z
  have hv:=edgeEndLoc_valid D e he
  change centerLocal z (tileAt z (D.tile z).2 (edgeEndLoc D e).2)=centerLocal z (edgeEndPoint e)
  rw [tileAt_center _ _ _ _ (D.nodesGood z (D.edgeEnd e he)) hv.2]
  change rotateI (D.tile z).2 (asIXY (rayPort (inverseDir (D.tile z).2 (if e.2.1 then .west else .north))))=_
  rw [rayPort_at_two,rotateI_ray,rotateDir_inverse]
  exact (corridor_end_chart e.1.1 e.1.2 e.2.1 2 (by omega)).symm
#print axioms edgeStartLoc_point
#print axioms edgeEndLoc_point
end ParityKS

namespace ParityKS
def LocalSkeletonEdge (D:GridUnitLayout) (s t:SiteLoc) : Prop :=
    (∃ z∈D.nodes,∃ a∈tileWires (D.tile z).1,s=(z,a.1)∧t=(z,a.2))∨
    (∃ e∈D.edges,s=edgeStartLoc D e∧t=edgeEndLoc D e)
inductive LocalSkeletonWalk (D:GridUnitLayout) : SiteLoc→SiteLoc→Prop where
  | refl (p:SiteLoc) : LocalSkeletonWalk D p p
  | step {p q t:SiteLoc} : LocalSkeletonWalk D p q→(LocalSkeletonEdge D q t∨LocalSkeletonEdge D t q)→LocalSkeletonWalk D p t
theorem localEdge_lift (D:GridUnitLayout) (s t:SiteLoc) (h:LocalSkeletonEdge D s t) :
    SkeletonEdge D (locPoint D s) (locPoint D t) := by
  rcases h with ⟨z,hz,a,ha,rfl,rfl⟩|⟨e,he,rfl,rfl⟩
  · exact Or.inl ⟨z,hz,a,ha,rfl,rfl⟩
  · exact Or.inr ⟨e,he,edgeStartLoc_point D e he,edgeEndLoc_point D e he⟩
theorem localWalk_lift (D:GridUnitLayout) (s t:SiteLoc) (h:LocalSkeletonWalk D s t) :
    SkeletonWalk D (locPoint D s) (locPoint D t) := by
  induction h with
  | refl=>exact .refl _
  | step h he ih=>exact .step ih (he.imp (localEdge_lift _ _ _) (localEdge_lift _ _ _))
structure LabeledDrawing (D:GridUnitLayout) (v:Nat) (ports:List (List Nat)) where
  roots:List SiteLoc
  label:SiteLoc→Nat
  count:roots.length=v+6*ports.length
  uniqueRoots:roots.Nodup
  rootValid:∀ s∈roots,validLoc D s
  rootLabel:∀ i:Nat,∀ hi:i<roots.length,label roots[i]=i
  rootBit:∀ s∈roots,locBit D s=false
  bound:∀ s,validLoc D s→label s<roots.length
  walk:∀ s,∀ hs:validLoc D s,LocalSkeletonWalk D (roots[label s]'(bound s hs)) s
  tileLabel:∀ z∈D.nodes,∀ a∈tileWires (D.tile z).1,label (z,a.1)=label (z,a.2)
  edgeLabel:∀ e∈D.edges,label (edgeStartLoc D e)=label (edgeEndLoc D e)
  edgeParity:∀ e∈D.edges,e.2.2=(locBit D (edgeStartLoc D e)^^locBit D (edgeEndLoc D e))
  factorLabel:∀ g:Nat,∀ hg:g<ports.length,∀ hz:g<D.factorNodes.length,∀ p∈gadgetF,
      let j:=(gadgetIndices v g ports[g])[gadgetF.idxOf p]?.getD 0
      label (D.factorNodes[g],p)=j
theorem labeledDrawing_tileParity (D:GridUnitLayout) (v:Nat) (ports:List (List Nat)) (L:LabeledDrawing D v ports) :
    SkeletonTileParity D (labelRef D L.label L.roots) := by
  intro z hz a ha
  obtain ⟨h1,h2,_,_⟩:=tile_wire_valid _ _ ha
  change (labelRef D L.label L.roots (locPoint D (z,a.1))).root=
    (labelRef D L.label L.roots (locPoint D (z,a.2))).root∧
      (labelRef D L.label L.roots (locPoint D (z,a.1))).neg= !(labelRef D L.label L.roots (locPoint D (z,a.2))).neg
  rw [labelRef_loc _ _ _ _ ⟨hz,h1⟩,labelRef_loc _ _ _ _ ⟨hz,h2⟩,L.tileLabel z hz a ha]
  exact ⟨rfl,tileBit_wire _ _ ha⟩
theorem labeledDrawing_endpointMatches (D:GridUnitLayout) (v:Nat) (ports:List (List Nat)) (L:LabeledDrawing D v ports) :
    EndpointMatches D (labelRef D L.label L.roots) := by
  intro e he
  rw [←edgeStartLoc_point D e he,←edgeEndLoc_point D e he,
     labelRef_loc _ _ _ _ (edgeStartLoc_valid D e he),labelRef_loc _ _ _ _ (edgeEndLoc_valid D e he),
     L.edgeLabel e he]
  refine ⟨rfl,?_⟩
  change locBit D (edgeEndLoc D e)=(locBit D (edgeStartLoc D e)^^e.2.2)
  rw [L.edgeParity e he]
  cases locBit D (edgeStartLoc D e) <;> cases locBit D (edgeEndLoc D e) <;> decide
#print axioms labeledDrawing_tileParity
#print axioms labeledDrawing_endpointMatches
end ParityKS

namespace ParityKS
theorem labeledDrawing_roots (D:GridUnitLayout) (v:Nat) (ports:List (List Nat)) (L:LabeledDrawing D v ports) (p:XY)
    (hp:p∈L.roots.map (locPoint D)) :
    p∈D.skeletonSites∧labelRef D L.label L.roots p=⟨p,false⟩ := by
  obtain ⟨s,hs,rfl⟩:=List.mem_map.mp hp
  obtain ⟨i,hi,rfl⟩:=List.getElem_of_mem hs
  have hv:=L.rootValid L.roots[i] (List.getElem_mem hi)
  refine ⟨locPoint_skeleton D _ hv,?_⟩
  rw [labelRef_loc D L.label L.roots _ hv,L.rootLabel i hi,List.getElem?_eq_getElem hi,Option.getD_some,L.rootBit _ (List.getElem_mem hi)]
theorem labeledDrawing_walks (D:GridUnitLayout) (v:Nat) (ports:List (List Nat)) (L:LabeledDrawing D v ports) (p:XY)
    (hp:p∈D.skeletonSites) : SkeletonWalk D (labelRef D L.label L.roots p).root p := by
  obtain ⟨s,hs,rfl⟩:=skeleton_loc D p hp
  rw [labelRef_loc D L.label L.roots _ hs,List.getElem?_eq_getElem (L.bound s hs),Option.getD_some]
  exact localWalk_lift _ _ _ (L.walk s hs)
theorem labeledDrawing_factorRef (D:GridUnitLayout) (v:Nat) (ports:List (List Nat)) (L:LabeledDrawing D v ports)
    (hl:ports.length=D.factorNodes.length) (g:Nat) (hg:g<ports.length) (p:XY) (hp:p∈gadgetF) :
    let j:=(gadgetIndices v g ports[g])[gadgetF.idxOf p]?.getD 0
    labelRef D L.label L.roots (D.factorPlace g p)=⟨(L.roots.map (locPoint D))[j]?.getD (0,0),false⟩ := by
  let j:Nat:=(gadgetIndices v g ports[g])[gadgetF.idxOf p]?.getD 0
  have hg':g<D.factorNodes.length:=by omega
  let z:=D.factorNodes[g]
  have hm:z∈D.factorNodes:=List.getElem_mem hg'
  have hk:(D.tile z).1=.factor:=of_decide_eq_true (List.mem_filter.mp hm).2
  have hs:validLoc D (z,p):=⟨(List.mem_filter.mp hm).1,by simpa [hk,tilePoints] using hp⟩
  have hlabel:L.label (z,p)=j:=L.factorLabel g hg hg' p hp
  have hj:j<L.roots.length:=by rw [←hlabel]; exact L.bound _ hs
  have hplace:D.factorPlace g p=locPoint D (z,p):=by simp [GridUnitLayout.factorPlace,List.getElem?_eq_getElem hg',locPoint,z]
  change labelRef D L.label L.roots (D.factorPlace g p)=⟨(L.roots.map (locPoint D))[j]?.getD (0,0),false⟩
  rw [hplace,labelRef_loc _ _ _ _ hs,hlabel,List.getElem?_eq_getElem hj,List.getElem?_eq_getElem (by simpa using hj)]
  simp [locBit,hk,tileBit]
theorem labeledDrawing_geometry (D:GridUnitLayout) (v:Nat) (ports:List (List Nat)) (L:LabeledDrawing D v ports)
    (hl:ports.length=D.factorNodes.length) (hn:D.nodes.Nodup) (hc:PortCoverage D)
    (hpc:∀ g:Nat,∀ hg:g<ports.length,ports[g].length=4)
    (hpb:∀ g:Nat,∀ hg:g<ports.length,∀ i∈ports[g],i<v) :
    FactorGeometry (gadgetPar D.active) (extendRef D (labelRef D L.label L.roots)) (L.roots.map (locPoint D))
      (assembledRoster ports D.factorPlace D.closeWires) v ports D.factorPlace D.closeWires := by
  exact unitLayout_skeleton_factorGeometry D v ports (L.roots.map (locPoint D)) (labelRef D L.label L.roots)
    hl hn hc (rootPoints_nodup D L.roots L.uniqueRoots L.rootValid) (by simpa using L.count)
    (labeledDrawing_roots D v ports L) (labelRef_root_mem D L.label L.roots L.bound)
    (labeledDrawing_walks D v ports L) (labeledDrawing_endpointMatches D v ports L)
    (labeledDrawing_tileParity D v ports L) hpc hpb (labeledDrawing_factorRef D v ports L hl)
#print axioms labeledDrawing_geometry
end ParityKS

namespace ParityKS
def fixCorridorParity (D:GridUnitLayout) (e:XY×Bool×Bool) : XY×Bool×Bool :=
    (e.1,e.2.1,locBit D (edgeStartLoc D e)^^locBit D (edgeEndLoc D e))
def reparityLayout (D:GridUnitLayout) : GridUnitLayout where
  nodes:=D.nodes
  tile:=D.tile
  edges:=D.edges.map (fixCorridorParity D)
  nodesGood:=D.nodesGood
  edgeNodup:=by
    rw [List.map_map]
    exact D.edgeNodup
  edgeStart:=by intro e he; obtain ⟨a,ha,rfl⟩:=List.mem_map.mp he; exact D.edgeStart a ha
  edgeEnd:=by intro e he; obtain ⟨a,ha,rfl⟩:=List.mem_map.mp he; exact D.edgeEnd a ha
  dirStart:=by intro e he; obtain ⟨a,ha,rfl⟩:=List.mem_map.mp he; exact D.dirStart a ha
  dirEnd:=by intro e he; obtain ⟨a,ha,rfl⟩:=List.mem_map.mp he; exact D.dirEnd a ha
theorem reparity_portCoverage (D:GridUnitLayout) (h:PortCoverage D) : PortCoverage (reparityLayout D) := by
  intro z hz d hd
  obtain ⟨e,he,hv⟩:=h z hz d hd
  exact ⟨fixCorridorParity D e,List.mem_map.mpr ⟨e,he,rfl⟩,hv⟩
theorem reparity_localEdge (D:GridUnitLayout) (s t:SiteLoc) (h:LocalSkeletonEdge D s t) :
    LocalSkeletonEdge (reparityLayout D) s t := by
  rcases h with h|⟨e,he,hs,ht⟩
  · exact Or.inl h
  · exact Or.inr ⟨fixCorridorParity D e,List.mem_map.mpr ⟨e,he,rfl⟩,hs,ht⟩
theorem reparity_localWalk (D:GridUnitLayout) (s t:SiteLoc) (h:LocalSkeletonWalk D s t) :
    LocalSkeletonWalk (reparityLayout D) s t := by
  induction h with
  | refl=>exact .refl _
  | step h he ih=>exact .step ih (he.imp (reparity_localEdge _ _ _) (reparity_localEdge _ _ _))
theorem reparity_edgeParity (D:GridUnitLayout) (e:XY×Bool×Bool) (he:e∈(reparityLayout D).edges) :
    e.2.2=(locBit (reparityLayout D) (edgeStartLoc (reparityLayout D) e)^^
       locBit (reparityLayout D) (edgeEndLoc (reparityLayout D) e)) := by
  obtain ⟨a,ha,rfl⟩:=List.mem_map.mp he
  rfl
def reparityLabels (D:GridUnitLayout) (v:Nat) (ports:List (List Nat)) (roots:List SiteLoc) (label:SiteLoc→Nat)
    (count:roots.length=v+6*ports.length) (uniqueRoots:roots.Nodup)
    (rootValid:∀ s∈roots,validLoc D s) (rootLabel:∀ i:Nat,∀ hi:i<roots.length,label roots[i]=i)
    (rootBit:∀ s∈roots,locBit D s=false)
    (bound:∀ s,validLoc D s→label s<roots.length)
    (walk:∀ s,∀ hs:validLoc D s,LocalSkeletonWalk D (roots[label s]'(bound s hs)) s)
    (tileLabel:∀ z∈D.nodes,∀ a∈tileWires (D.tile z).1,label (z,a.1)=label (z,a.2))
    (edgeLabel:∀ e∈D.edges,label (edgeStartLoc D e)=label (edgeEndLoc D e))
    (factorLabel:∀ g:Nat,∀ hg:g<ports.length,∀ hz:g<D.factorNodes.length,∀ p∈gadgetF,
      let j:=(gadgetIndices v g ports[g])[gadgetF.idxOf p]?.getD 0; label (D.factorNodes[g],p)=j) :
    LabeledDrawing (reparityLayout D) v ports where
  roots:=roots
  label:=label
  count:=count
  uniqueRoots:=uniqueRoots
  rootValid:=rootValid
  rootLabel:=rootLabel
  rootBit:=rootBit
  bound:=bound
  walk:=fun s hs=>reparity_localWalk _ _ _ (walk s hs)
  tileLabel:=tileLabel
  edgeLabel:=by
    intro e he
    obtain ⟨a,ha,rfl⟩:=List.mem_map.mp he
    exact edgeLabel a ha
  edgeParity:=reparity_edgeParity D
  factorLabel:=factorLabel
#print axioms reparityLabels
end ParityKS

namespace ParityKS
theorem layoutActive_positive (D:GridUnitLayout) (p:XY) (hp:p∈D.active) : 0<p.1∧0<p.2 := by
  rcases List.mem_append.mp hp with hs|he
  · obtain ⟨z,hz,hs'⟩:=List.mem_flatMap.mp hs
    have hgood:=D.nodesGood z hz
    have hn:=tile_site_near2 D z p hz hs'
    unfold goodCenter nearXY at *
    omega
  · obtain ⟨e,hee,hp'⟩:=List.mem_flatMap.mp he
    obtain ⟨q,hq,rfl⟩:=List.mem_map.mp hp'
    have hgood:=D.nodesGood e.1 (D.edgeStart e hee)
    unfold goodCenter at hgood
    unfold corridorAt
    split <;> simp <;> omega
def layoutX (D:GridUnitLayout) : Nat := (D.active.map Prod.fst).sum+1
def layoutY (D:GridUnitLayout) : Nat := (D.active.map Prod.snd).sum+1
theorem le_sum_of_mem (l:List Nat) (a:Nat) (ha:a∈l) : a≤l.sum := by
  induction l with
  | nil=>simp at ha
  | cons b r ih=>
    rcases List.mem_cons.mp ha with rfl|h
    · simp
    · have he:=ih h
      simp; omega
theorem layout_outerZero (D:GridUnitLayout) : outerZero (gadgetPar D.active) (layoutX D) (layoutY D) := by
  intro i j h
  by_cases hm:(i,j)∈D.active
  · have hp:=layoutActive_positive D (i,j) hm
    have hx:i≤(D.active.map Prod.fst).sum:=le_sum_of_mem _ _ (List.mem_map.mpr ⟨(i,j),hm,rfl⟩)
    have hy:j≤(D.active.map Prod.snd).sum:=le_sum_of_mem _ _ (List.mem_map.mpr ⟨(i,j),hm,rfl⟩)
    unfold layoutX layoutY at h
    simp at hp
    omega
  · simp [gadgetPar,hm]
#print axioms layout_outerZero
end ParityKS

namespace ParityBridge
open ParityKS PairPad
theorem labeledDrawing_equalCount (D:GridUnitLayout) (v:Nat) (ports:List (List Nat)) (L:LabeledDrawing D v ports)
    (hl:ports.length=D.factorNodes.length) (hn:D.nodes.Nodup) (hc:PortCoverage D)
    (hpc:∀ g:Nat,∀ hg:g<ports.length,ports[g].length=4)
    (hpb:∀ g:Nat,∀ hg:g<ports.length,∀ i∈ports[g],i<v) :
    let P:=gadgetPar D.active
    let X:=layoutX D
    let Y:=layoutY D
    let N:=max X Y+3
    let Q:=appendDummyP P X Y
    let m:=(points Q (X+3) (Y+3)).length
    let p:=m/2
    let a:=padNum N
    let pop:=fixedConfigs m N p
    ∃ A:Grid, signedCell P A ∧ capOne (prefGrid A) ∧
    let obs:=obsCfg P A X Y N
    let l:=cfgEvents Q (X+3) (Y+3) N obs
    2*p=m ∧ obs∈pop ∧ anchorCapK 2 l ∧ ¬anchorCap l ∧
    pop.length=pascalChoose (m+2*a) (p+a) ∧
    (cfgTail Q (X+3) (Y+3) N p).length+2*(cspValue v ports)*2^a=pop.length ∧
    (∀ q∈pop,(cfgBits q).length=m+2*a ∧ (cfgBits q).count true=p+a ∧
         (cfgEvents Q (X+3) (Y+3) N q).map posBit=cfgBits q ∧
         (cfgEvents Q (X+3) (Y+3) N q).map xyEvent=l.map xyEvent) ∧
    (∀ q∈pop,∀ r∈pop,cfgBits q=cfgBits r→q=r) ∧
    (∀ b∈fixedLabels (m+2*a) (p+a),∃ q∈pop,cfgBits q=b) := by
  exact certified_equal_count (gadgetPar D.active) (layoutX D) (layoutY D) (max (layoutX D) (layoutY D)+3) _ _ _ v ports _ _ (labeledDrawing_geometry D v ports L hl hn hc hpc hpb)
    (layout_outerZero D) (by omega) (by omega)
#print axioms labeledDrawing_equalCount
end ParityBridge

namespace ParityKS
theorem layout_flatMap_bound (l:List α) (f:α→List β) (b:Nat) (h:∀ p∈l,(f p).length≤b) :
    (l.flatMap f).length≤l.length*b := by
  induction l with
  | nil=>simp
  | cons p l ih=>
    have h1:=h p (by simp)
    have h2:=ih (fun q hq=>h q (by simp [hq]))
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega
theorem layoutActive_size (D:GridUnitLayout) :
    D.active.length≤10*D.nodes.length+100*D.edges.length := by
  have hn:=layout_flatMap_bound D.nodes D.tileSites 10 (by
    intro z hz
    unfold GridUnitLayout.tileSites
    rw [List.length_map]
    cases (D.tile z).1 <;> decide)
  have he:=layout_flatMap_bound D.edges D.edgeSites 100 (by
    intro e he
    unfold GridUnitLayout.edgeSites corridorInterior
    rw [List.length_map]
    exact Nat.le_trans (List.length_filter_le _ _) (by
      cases e.2.2 <;> decide))
  simp only [GridUnitLayout.active,List.length_append]
  omega
theorem layout_bounds_coord (D:GridUnitLayout) (B:Nat)
    (hb:∀ z∈D.nodes,z.1≤B∧z.2≤B) (p:XY) (hp:p∈D.active) :
    p.1≤100*B+10∧p.2≤100*B+10 := by
  rcases List.mem_append.mp hp with h|h
  · obtain ⟨z,hz,hp'⟩:=List.mem_flatMap.mp h
    have hh:=tile_site_near2 D z p hz hp'
    have hB:=hb z hz
    unfold nearXY at hh
    omega
  · obtain ⟨e,he,hp'⟩:=List.mem_flatMap.mp h
    obtain ⟨q,hq,rfl⟩:=List.mem_map.mp hp'
    have hB:=hb e.1 (D.edgeStart e he)
    have hB':=hb _ (D.edgeEnd e he)
    have hh:=fixedCorridor_bounds e.2.2 q (List.mem_filter.mp hq).1
    rcases e with ⟨⟨x,y⟩,v,b⟩
    cases v <;> simp [corridorAt] at hB hB' ⊢ <;> omega
theorem sum_map_bound (l:List α) (f:α→Nat) (B:Nat) (h:∀ a∈l,f a≤B) :
    (l.map f).sum≤l.length*B := by
  induction l with
  | nil=>simp
  | cons a l ih=>
    have h1:=h a (by simp)
    have h2:=ih (fun a ha=>h a (by simp [ha]))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega
theorem layoutN_bound (D:GridUnitLayout) (B:Nat)
    (hb:∀ z∈D.nodes,z.1≤B∧z.2≤B) :
    max (layoutX D) (layoutY D)+3≤(10*D.nodes.length+100*D.edges.length)*(100*B+10)+4 := by
  have hx:=sum_map_bound D.active Prod.fst (100*B+10) (fun a ha=>(layout_bounds_coord D B hb a ha).1)
  have hy:=sum_map_bound D.active Prod.snd (100*B+10) (fun a ha=>(layout_bounds_coord D B hb a ha).2)
  have hsize:=Nat.mul_le_mul_right (100*B+10) (layoutActive_size D)
  unfold layoutX layoutY
  omega
theorem points_size_bound (P:Nat→Nat→Bool) (X Y:Nat) : (points P X Y).length≤X*Y := by
  unfold points allCells
  apply Nat.le_trans (List.length_filter_le _ _)
  have hh:=layout_flatMap_bound (List.range X) (fun i=>(List.range Y).map fun j=>(i,j)) Y (by intro p hp; simp)
  simpa using hh
theorem padded_size_bound (P:Nat→Nat→Bool) (X Y N:Nat) (hx:X+3≤N) (hy:Y+3≤N) :
    (points (appendDummyP P X Y) (X+3) (Y+3)).length+2*PairPad.padNum N≤N*N+6*(N+2)*(N+3) := by
  have hm:=points_size_bound (appendDummyP P X Y) (X+3) (Y+3)
  have hm':(X+3)*(Y+3)≤N*N:=Nat.mul_le_mul hx hy
  have hg:(PairPad.gridIdx N).length≤PairPad.U N:=by
    unfold PairPad.gridIdx
    simpa using List.length_filter_le (fun u=>u%PairPad.K N != 0) (List.range (PairPad.U N))
  unfold PairPad.padNum
  unfold PairPad.U PairPad.K at hg ⊢
  rw [Nat.mul_assoc 6 (N+2) (N+3)]
  omega
#print axioms layoutActive_size
#print axioms layoutN_bound
#print axioms padded_size_bound
end ParityKS

namespace ParityBridge
open ParityKS PairPad
def DrawingEqualCount (D:GridUnitLayout) (v:Nat) (ports:List (List Nat)) : Prop :=
    let P:=gadgetPar D.active
    let X:=layoutX D
    let Y:=layoutY D
    let N:=max X Y+3
    let Q:=appendDummyP P X Y
    let m:=(points Q (X+3) (Y+3)).length
    let p:=m/2
    let a:=padNum N
    let pop:=fixedConfigs m N p
    ∃ A:Grid, signedCell P A ∧ capOne (prefGrid A) ∧
    let obs:=obsCfg P A X Y N
    let l:=cfgEvents Q (X+3) (Y+3) N obs
    2*p=m ∧ obs∈pop ∧ anchorCapK 2 l ∧ ¬anchorCap l ∧
    pop.length=pascalChoose (m+2*a) (p+a) ∧
    (cfgTail Q (X+3) (Y+3) N p).length+2*(cspValue v ports)*2^a=pop.length ∧
    (∀ q∈pop,(cfgBits q).length=m+2*a ∧ (cfgBits q).count true=p+a ∧
         (cfgEvents Q (X+3) (Y+3) N q).map posBit=cfgBits q ∧
         (cfgEvents Q (X+3) (Y+3) N q).map xyEvent=l.map xyEvent) ∧
    (∀ q∈pop,∀ r∈pop,cfgBits q=cfgBits r→q=r) ∧
    (∀ b∈fixedLabels (m+2*a) (p+a),∃ q∈pop,cfgBits q=b)
theorem rawDrawing_equalCount (D:GridUnitLayout) (v:Nat) (ports:List (List Nat)) (roots:List SiteLoc) (label:SiteLoc→Nat)
    (hl:ports.length=D.factorNodes.length) (hn:D.nodes.Nodup) (hc:PortCoverage D)
    (hpc:∀ g:Nat,∀ hg:g<ports.length,ports[g].length=4)
    (hpb:∀ g:Nat,∀ hg:g<ports.length,∀ i∈ports[g],i<v)
    (count:roots.length=v+6*ports.length) (uniqueRoots:roots.Nodup)
    (rootValid:∀ s∈roots,validLoc D s) (rootLabel:∀ i:Nat,∀ hi:i<roots.length,label roots[i]=i)
    (rootBit:∀ s∈roots,locBit D s=false)
    (bound:∀ s,validLoc D s→label s<roots.length)
    (walk:∀ s,∀ hs:validLoc D s,LocalSkeletonWalk D (roots[label s]'(bound s hs)) s)
    (tileLabel:∀ z∈D.nodes,∀ a∈tileWires (D.tile z).1,label (z,a.1)=label (z,a.2))
    (edgeLabel:∀ e∈D.edges,label (edgeStartLoc D e)=label (edgeEndLoc D e))
    (factorLabel:∀ g:Nat,∀ hg:g<ports.length,∀ hz:g<D.factorNodes.length,∀ p∈gadgetF,
      let j:=(gadgetIndices v g ports[g])[gadgetF.idxOf p]?.getD 0; label (D.factorNodes[g],p)=j) :
    DrawingEqualCount (reparityLayout D) v ports := by
  exact labeledDrawing_equalCount (reparityLayout D) v ports
    (reparityLabels D v ports roots label count uniqueRoots rootValid rootLabel rootBit bound walk tileLabel edgeLabel factorLabel)
      hl hn (reparity_portCoverage D hc) hpc hpb
#print axioms rawDrawing_equalCount
end ParityBridge

namespace StrictGuard2
structure Event where
  x:Int
  y:Int
  w:Int
  deriving DecidableEq, Repr
def fs (l:List Event) (p:Event→Bool):Int:=((l.filter p).map Event.w).sum
def side (x a:Int) (b:Bool):Bool:=if b then decide (x<a) else decide (a<x)
def xs (l:List Event) (a:Int) (b:Bool):Int:=fs l (fun e=>side e.x a b)
def quad (l:List Event) (a b:Int) (L B:Bool):Int:=fs l (fun e=>side e.x a L&&side e.y b B)
def cap (z:Int):Prop:=-1≤z∧z≤1
def anchorCap (l:List Event):Prop:=∀ e∈l,∀ L B,cap (quad l e.x e.y L B)
theorem fs_append (l r:List Event) (p:Event→Bool):fs (l++r) p=fs l p+fs r p:=by simp [fs,List.filter_append,List.map_append,List.sum_append]
theorem fs_congr (l:List Event) (p q:Event→Bool) (h:∀ e∈l,p e=q e):fs l p=fs l q:=by
  unfold fs; rw [List.filter_congr h]
theorem quad_append (l r:List Event) (a b:Int) (L B:Bool):quad (l++r) a b L B=quad l a b L B+quad r a b L B:=fs_append _ _ _
theorem fs_false (l:List Event):fs l (fun _=>false)=0:=by
  induction l with
  | nil=>rfl
  | cons a l ih=>simpa [fs] using ih
theorem quad_above (l:List Event) (a b:Int) (L:Bool) (h:∀ e∈l,b<e.y):
    quad l a b L false=xs l a L∧quad l a b L true=0:=by
  constructor
  · apply fs_congr; intro e he; simp [side,h e he]
  · unfold quad; rw [fs_congr l _ (fun _=>false) (by intro e he; simp [side,show ¬e.y<b by have hh:=h e he; omega])]
    exact fs_false l
theorem quad_below (l:List Event) (a b:Int) (L:Bool) (h:∀ e∈l,e.y<b):
    quad l a b L true=xs l a L∧quad l a b L false=0:=by
  constructor
  · apply fs_congr; intro e he; simp [side,h e he]
  · unfold quad; rw [fs_congr l _ (fun _=>false) (by intro e he; simp [side,show ¬b<e.y by have hh:=h e he; omega])]
    exact fs_false l
theorem quad_tie (l:List Event) (a b:Int) (L B:Bool) (h:∀ e∈l,e.y=b):
    quad l a b L B=0:=by
  unfold quad; rw [fs_congr l _ (fun _=>false) (by intro e he; cases B <;> simp [side,h e he])]
  exact fs_false l
theorem even_cap (z:Int) (h:cap z) (hp:z%2=0):z=0:=by unfold cap at h; omega
theorem guard_cut_zero (O B U V:List Event) (a yB yU yV:Int) (L:Bool)
    (hBU:yB<yU) (hUV:yU<yV)
    (hO:∀ e∈O,yB<e.y∧e.y<yU)
    (hB:∀ e∈B,e.y=yB) (hU:∀ e∈U,e.y=yU) (hV:∀ e∈V,e.y=yV)
    (hpar:xs O a L%2=0∧xs B a L%2=0∧xs U a L%2=0∧xs V a L%2=0)
    (hcapB:cap (quad (O++B++U++V) a yB L false))
    (hcapUhi:cap (quad (O++B++U++V) a yU L false))
    (hcapUlo:cap (quad (O++B++U++V) a yU L true))
    (hcapV:cap (quad (O++B++U++V) a yV L true)):
    xs O a L=0∧xs B a L=0∧xs U a L=0∧xs V a L=0:=by
  have hOB:=quad_above O a yB L (fun e he=>(hO e he).1)
  have hOU:=quad_below O a yU L (fun e he=>(hO e he).2)
  have hOV:=quad_below O a yV L (fun e he=>by have h:=(hO e he).2; omega)
  have hUB:=quad_above U a yB L (fun e he=>by rw [hU e he]; exact hBU)
  have hVB:=quad_above V a yB L (fun e he=>by rw [hV e he]; omega)
  have hVU:=quad_above V a yU L (fun e he=>by rw [hV e he]; exact hUV)
  have hBU':=quad_below B a yU L (fun e he=>by rw [hB e he]; exact hBU)
  have hBV:=quad_below B a yV L (fun e he=>by rw [hB e he]; omega)
  have hUV':=quad_below U a yV L (fun e he=>by rw [hU e he]; exact hUV)
  simp only [quad_append,hOB.1,quad_tie B a yB L false hB,hUB.1,hVB.1] at hcapB
  simp only [quad_append,hOU.2,hBU'.2,quad_tie U a yU L false hU,hVU.1] at hcapUhi
  simp only [quad_append,hOU.1,hBU'.1,quad_tie U a yU L true hU,hVU.2] at hcapUlo
  simp only [quad_append,hOV.1,hBV.1,hUV'.1,quad_tie V a yV L true hV] at hcapV
  unfold cap at *
  omega
#print axioms guard_cut_zero
end StrictGuard2

namespace StrictGuard2
def total (l:List Event):Int:=(l.map Event.w).sum
theorem fs_cons (e:Event) (l:List Event) (p:Event→Bool):fs (e::l) p=(if p e then e.w else 0)+fs l p:=by
  cases h:p e <;> simp [fs,h]
theorem xs_cons (e:Event) (l:List Event) (a:Int) (L:Bool):xs (e::l) a L=(if side e.x a L then e.w else 0)+xs l a L:=fs_cons _ _ _
theorem xs_append (l r:List Event) (a:Int) (L:Bool):xs (l++r) a L=xs l a L+xs r a L:=fs_append _ _ _
theorem fs_eq_zero (l:List Event) (p:Event→Bool) (h:∀ e∈l,p e=false):fs l p=0:=by
  rw [fs_congr _ _ _ h]; exact fs_false l
theorem fs_all (l:List Event) (p:Event→Bool) (h:∀ e∈l,p e=true):fs l p=total l:=by
  induction l with
  | nil=>rfl
  | cons a ls ih=>
    rw [fs_cons,h a (by simp)]
    exact congrArg (a.w+·) (ih (fun e he=>h e (by simp [he])))
theorem fs_zero_weights (l:List Event) (p:Event→Bool) (h:∀ e∈l,e.w=0):fs l p=0:=by
  induction l with
  | nil=>rfl
  | cons a ls ih=>rw [fs_cons,h a (by simp),ih (fun e he=>h e (by simp [he]))]; split <;> rfl
theorem prefix_forces (l:List Event) (hs:l.Pairwise (fun a b=>a.x<b.x))
    (hp:∀ e∈l,xs l e.x true=0) (ht:total l=0):∀ e∈l,e.w=0:=by
  induction l with
  | nil=>simp
  | cons a ls ih=>
    rw [List.pairwise_cons] at hs
    have htotal:total (a::ls)=a.w+total ls:=rfl
    have ha:a.w=0:=by
      cases ls with
      | nil=>simpa [total] using ht
      | cons b bs=>
        have hab:=hs.1 b (by simp)
        have hb:=hp b (by simp)
        rw [xs_cons] at hb
        have h0:xs (b::bs) b.x true=0:=by
          apply fs_eq_zero
          intro e he
          rcases List.mem_cons.mp he with rfl|he
          · simp [side]
          · have ht: b.x<e.x:=(List.pairwise_cons.mp hs.2).1 e he
            simp [side,show ¬e.x<b.x by omega]
        simpa [side,hab,h0] using hb
    have htail:∀ e∈ls,xs ls e.x true=0:=by
      intro e he; have h0:=hp e (by simp [he]); rw [xs_cons,ha] at h0; simpa using h0
    have ht':total ls=0:=by omega
    intro e he; rcases List.mem_cons.mp he with rfl|he
    · exact ha
    · exact ih hs.2 htail ht' e he
theorem guard_row_zero (l:List Event) (hs:l.Pairwise (fun a b=>a.x<b.x)) (hl:2≤l.length)
    (hp:∀ e∈l,∀ L,xs l e.x L=0):∀ e∈l,e.w=0:=by
  apply prefix_forces l hs (fun e he=>hp e he true)
  cases l with
  | nil=>simp at hl
  | cons a ls=>
    cases ls with
    | nil=>simp at hl
    | cons b bs=>
      rw [List.pairwise_cons] at hs
      have hab:=hs.1 b (by simp)
      have hb:=hp b (by simp) true
      rw [xs_cons] at hb
      have h0:xs (b::bs) b.x true=0:=by
        apply fs_eq_zero
        intro e he
        rcases List.mem_cons.mp he with rfl|he
        · simp [side]
        · have ht: b.x<e.x:=(List.pairwise_cons.mp hs.2).1 e he
          simp [side,show ¬e.x<b.x by omega]
      have ha:a.w=0:=by simpa [side,hab,h0] using hb
      have hR:=hp a (by simp) false
      rw [xs_cons] at hR
      have hsum:xs (b::bs) a.x false=total (b::bs):=by
        apply fs_all; intro e he; simp [side,hs.1 e he]
      rw [hsum] at hR
      simp [side] at hR
      change a.w+total (b::bs)=0
      omega
theorem prefix_split (l:List Event) (a:Int):
    xs l (a+1) true=xs l a true+fs l (fun e=>decide (e.x=a)):=by
  induction l with
  | nil=>rfl
  | cons e ls ih=>
    rw [xs_cons,xs_cons,fs_cons,ih]
    by_cases h:e.x<a
    · simp [side,h,show e.x<a+1 by omega,show e.x≠a by omega]; omega
    · by_cases hh:e.x=a
      · simp [side,hh]; omega
      · simp [side,h,hh,show ¬e.x<a+1 by omega]
theorem singleton_x (l:List Event) (e:Event) (hn:l.Nodup) (he:e∈l)
    (h:∀ f∈l,f.x=e.x→f=e):fs l (fun f=>decide (f.x=e.x))=e.w:=by
  induction l with
  | nil=>simp at he
  | cons a ls ih=>
    rw [List.nodup_cons] at hn
    rw [fs_cons]
    rcases List.mem_cons.mp he with rfl|he
    · have h0:fs ls (fun f=>decide (f.x=e.x))=0:=by
        apply fs_eq_zero
        intro f hf
        have hne:f.x≠e.x:=fun hh=>hn.1 (h f (by simp [hf]) hh ▸ hf)
        simp [hne]
      simp [h0]
    · have hne:a.x≠e.x:=by
        intro h'; have ha:=h a (by simp) h'; exact hn.1 (ha.symm ▸ he)
      simp [hne,ih hn.2 he (fun f hf hh=>h f (by simp [hf]) hh)]
theorem isolate_probe (O:List Event) (e:Event) (hn:O.Nodup) (he:e∈O)
    (h:∀ f∈O,f.x=e.x→f=e) (h0:xs O e.x true=0) (h1:xs O (e.x+1) true=0):e.w=0:=by
  rw [prefix_split,singleton_x O e hn he h,h0] at h1; omega
def halfQuad (l:List Event) (a b:Int) (L B:Bool):Int:=
  fs l (fun e=>(decide (e.x<a)==L)&&(decide (e.y<b)==B))
def fullCap (l:List Event):Prop:=∀ a b L B,cap (halfQuad l a b L B)
theorem strict_to_half (l:List Event) (a b:Int) (L B:Bool):
    quad l a b L B=halfQuad l (a+(if L then 0 else 1)) (b+(if B then 0 else 1)) L B:=by
  apply fs_congr
  intro e he
  have hx:decide (a<e.x)= !decide (e.x<a+1):=by apply Bool.eq_iff_iff.mpr; simp; omega
  have hy:decide (b<e.y)= !decide (e.y<b+1):=by apply Bool.eq_iff_iff.mpr; simp; omega
  cases L <;> cases B <;> simp_all [side]
theorem probe_cover_cap (l pad:List Event) (hz:∀ e∈pad,e.w=0)
    (hc:∀ a b:Int,∃ e∈pad,∀ f∈l,∀ L B,(side f.x e.x L&&side f.y e.y B)=((decide (f.x<a)==L)&&(decide (f.y<b)==B))):
    anchorCap (l++pad)↔fullCap l:=by
  constructor
  · intro h a b L B
    obtain ⟨e,he,hcover⟩:=hc a b
    have h0:=h e (List.mem_append.mpr (Or.inr he)) L B
    rw [quad_append,show quad pad e.x e.y L B=0 from fs_zero_weights pad _ hz] at h0
    have hEq:quad l e.x e.y L B=halfQuad l a b L B:=fs_congr _ _ _ (fun f hf=>hcover f hf L B)
    rw [hEq] at h0
    simpa using h0
  · intro h e he L B
    rw [quad_append,show quad pad e.x e.y L B=0 from fs_zero_weights pad _ hz,Int.add_zero,strict_to_half]
    exact h _ _ _ _
#print axioms guard_row_zero
#print axioms prefix_split
#print axioms isolate_probe
#print axioms strict_to_half
#print axioms probe_cover_cap
end StrictGuard2

namespace StrictGuard2
theorem even_fs (l:List Event) (p:Event→Bool) (h:∀ e∈l,e.w%2=0):fs l p%2=0:=by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    rw [fs_cons]
    have h1:=h a (by simp)
    have h2:=ih (fun e he=>h e (by simp [he]))
    split <;> omega
theorem guarded_cap (old probes B U V:List Event) (X:List Int) (yB yU yV:Int)
    (hBU:yB<yU) (hUV:yU<yV)
    (hO:∀ e∈old++probes,yB<e.y∧e.y<yU)
    (hB:∀ e∈B,e.y=yB) (hU:∀ e∈U,e.y=yU) (hV:∀ e∈V,e.y=yV)
    (hOld:∀ a∈X,∀ L,xs old a L%2=0)
    (hProbesEven:∀ e∈probes,e.w%2=0)
    (hBEven:∀ e∈B,e.w%2=0) (hUEven:∀ e∈U,e.w%2=0) (hVEven:∀ e∈V,e.w%2=0)
    (hBsort:B.Pairwise (fun e f=>e.x<f.x)) (hUsort:U.Pairwise (fun e f=>e.x<f.x)) (hVsort:V.Pairwise (fun e f=>e.x<f.x))
    (hBL:2≤B.length) (hUL:2≤U.length) (hVL:2≤V.length)
    (hBx:∀ e∈B,e.x∈X) (hUx:∀ e∈U,e.x∈X) (hVx:∀ e∈V,e.x∈X)
    (hBcover:∀ a∈X,∃ e∈B,e.x=a) (hUcover:∀ a∈X,∃ e∈U,e.x=a) (hVcover:∀ a∈X,∃ e∈V,e.x=a)
    (hN:(old++probes).Nodup)
    (hPuniq:∀ e∈probes,∀ f∈old++probes,f.x=e.x→f=e)
    (hPx:∀ e∈probes,e.x∈X∧e.x+1∈X)
    (hcover:∀ a b:Int,∃ e∈probes,∀ f∈old,∀ L K,
      (side f.x e.x L&&side f.y e.y K)=((decide (f.x<a)==L)&&(decide (f.y<b)==K))):
    anchorCap (old++probes++B++U++V)↔
      fullCap old∧(∀ e∈probes,e.w=0)∧(∀ e∈B,e.w=0)∧(∀ e∈U,e.w=0)∧(∀ e∈V,e.w=0):=by
  let O:=old++probes
  let pad:=probes++B++U++V
  have hassoc:O++B++U++V=old++pad:=by simp [O,pad,List.append_assoc]
  constructor
  · intro hc
    have hCut:∀ a∈X,∀ L,xs O a L=0∧xs B a L=0∧xs U a L=0∧xs V a L=0:=by
      intro a ha L
      obtain ⟨b,hb,hbx⟩:=hBcover a ha
      obtain ⟨u,hu,hux⟩:=hUcover a ha
      obtain ⟨v,hv,hvx⟩:=hVcover a ha
      have hbc:=hc b (by simp [hb]) L false
      have huh:=hc u (by simp [hu]) L false
      have hul:=hc u (by simp [hu]) L true
      have hvc:=hc v (by simp [hv]) L true
      rw [hbx,hB b hb] at hbc
      rw [hux,hU u hu] at huh hul
      rw [hvx,hV v hv] at hvc
      have h1:xs O a L%2=0:=by
        unfold O; rw [xs_append]
        have h2:=hOld a ha L
        have h3:=even_fs probes (fun e=>side e.x a L) hProbesEven
        change xs probes a L%2=0 at h3
        omega
      exact guard_cut_zero O B U V a yB yU yV L hBU hUV hO hB hU hV
        ⟨h1,even_fs B _ hBEven,even_fs U _ hUEven,even_fs V _ hVEven⟩ hbc huh hul hvc
    have hzB:=guard_row_zero B hBsort hBL (fun e he L=>(hCut e.x (hBx e he) L).2.1)
    have hzU:=guard_row_zero U hUsort hUL (fun e he L=>(hCut e.x (hUx e he) L).2.2.1)
    have hzV:=guard_row_zero V hVsort hVL (fun e he L=>(hCut e.x (hVx e he) L).2.2.2)
    have hzP:∀ e∈probes,e.w=0:=by
      intro e he
      obtain ⟨h0,h1⟩:=hPx e he
      exact isolate_probe O e hN (List.mem_append.mpr (Or.inr he)) (hPuniq e he) (hCut e.x h0 true).1 (hCut (e.x+1) h1 true).1
    have hzPad:∀ e∈pad,e.w=0:=by
      intro e he
      simp only [pad,List.mem_append] at he
      rcases he with ((h|h)|h)|h
      · exact hzP e h
      · exact hzB e h
      · exact hzU e h
      · exact hzV e h
    have hFull:fullCap old:=(probe_cover_cap old pad hzPad (by
      intro a b; obtain ⟨e,he,h⟩:=hcover a b; exact ⟨e,by simp [pad,he],h⟩)).mp (by rwa [←hassoc])
    exact ⟨hFull,hzP,hzB,hzU,hzV⟩
  · rintro ⟨hfull,hp,hb,hu,hv⟩
    have hzPad:∀ e∈pad,e.w=0:=by
      intro e he
      simp only [pad,List.mem_append] at he
      rcases he with ((h|h)|h)|h
      · exact hp e h
      · exact hb e h
      · exact hu e h
      · exact hv e h
    change anchorCap (O++B++U++V)
    rw [hassoc]
    exact (probe_cover_cap old pad hzPad (by
      intro a b; obtain ⟨e,he,h⟩:=hcover a b; exact ⟨e,by simp [pad,he],h⟩)).mpr hfull
#print axioms guarded_cap
end StrictGuard2

namespace StrictGuard2
def scale (H:Nat):Nat:=2*H+4
def oldX (H r:Nat):Nat:=scale H*(r+1)
def oldY (r:Nat):Nat:=2*(r+1)
def probeX (H k:Nat):Nat:=2*k+2*(k/(H+1))+2
def probeY (H k:Nat):Nat:=2*(k%(H+1))+1
def guardX (H k:Nat):Nat:=probeX H (k/2)+k%2
def probeN (W H:Nat):Nat:=(W+1)*(H+1)
theorem probe_coord (H i j:Nat) (hj:j≤H):
    probeX H (i*(H+1)+j)=scale H*i+2*j+2∧probeY H (i*(H+1)+j)=2*j+1:=by
  have hd:(i*(H+1)+j)/(H+1)=i:=by rw [Nat.mul_comm i,Nat.mul_add_div (by omega),Nat.div_eq_of_lt (by omega),Nat.add_zero]
  have hm:(i*(H+1)+j)%(H+1)=j:=by rw [Nat.mul_comm i,Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega)]
  unfold probeX probeY scale
  rw [hd,hm]
  constructor
  · simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc]
    rw [Nat.mul_comm i H]; omega
  · rfl
theorem probe_index (W H i j:Nat) (hi:i≤W) (hj:j≤H):
    i*(H+1)+j<probeN W H:=by
  have hh:=Nat.mul_le_mul_right (H+1) hi
  unfold probeN
  rw [Nat.add_mul,Nat.one_mul]
  omega
theorem probe_gap (H i j r:Nat) (hj:j≤H):
    (r<i→oldX H r<probeX H (i*(H+1)+j))∧
    (i≤r→probeX H (i*(H+1)+j)+1<oldX H r)∧
    (r<i→oldY r<2*i+1)∧(i≤r→2*i+1<oldY r):=by
  rw [(probe_coord H i j hj).1]
  have hS:0<scale H:=by unfold scale; omega
  constructor
  · intro hr
    have hh:=Nat.mul_le_mul_left (scale H) (show r+1≤i by omega)
    unfold oldX
    omega
  constructor
  · intro hr
    have hh:=Nat.mul_le_mul_left (scale H) (show i+1≤r+1 by omega)
    rw [Nat.mul_add,Nat.mul_one] at hh
    unfold oldX
    have h2:2*j+3<scale H:=by unfold scale; omega
    omega
  · unfold oldY; omega
theorem probeX_sep (H k l:Nat) (h:k<l):probeX H k+1<probeX H l:=by
  have hh:=Nat.div_le_div_right (c:=H+1) (Nat.le_of_lt h)
  unfold probeX; omega
theorem guardX_strict (H k l:Nat) (h:k<l):guardX H k<guardX H l:=by
  have hd:=Nat.div_le_div_right (c:=2) (Nat.le_of_lt h)
  by_cases he:k/2=l/2
  · unfold guardX; rw [he]
    have hr:k%2<l%2:=by omega
    omega
  · have hlt:k/2<l/2:=by omega
    have hp:=probeX_sep H _ _ hlt
    unfold guardX; omega
theorem guard_x_at (H k:Nat) (j:Nat) (hj:j<2):guardX H (2*k+j)=probeX H k+j:=by
  unfold guardX
  rw [Nat.mul_add_div (by decide),Nat.mul_add_mod,Nat.div_eq_of_lt hj,Nat.mod_eq_of_lt hj,Nat.add_zero]
theorem monotone_cut (f:Nat→Int) (h:∀ r s,r≤s→f r≤f s) (W:Nat) (a:Int):
    ∃ i≤W,∀ r<W,(f r<a↔r<i):=by
  induction W with
  | zero=>exact ⟨0,by decide,by omega⟩
  | succ W ih=>
    by_cases hw:f W<a
    · refine ⟨W+1,by omega,?_⟩
      intro r hr
      have hr':=h r W (by omega)
      omega
    · obtain ⟨i,hi,hI⟩:=ih
      refine ⟨i,by omega,?_⟩
      intro r hr
      by_cases hR:r=W
      · subst r; omega
      · exact hI r (by omega)
theorem oldX_mono (H r s:Nat) (h:r≤s):(oldX H r:Int)≤(oldX H s:Int):=by
  have hh:=Nat.mul_le_mul_left (scale H) (show r+1≤s+1 by omega)
  exact_mod_cast hh
theorem oldY_mono (r s:Nat) (h:r≤s):(oldY r:Int)≤(oldY s:Int):=by unfold oldY; omega
#print axioms probe_coord
#print axioms probe_gap
#print axioms probeX_sep
#print axioms guardX_strict
#print axioms guard_x_at
#print axioms monotone_cut
end StrictGuard2

namespace StrictGuard2
def probeEvents (W H:Nat) (w:Nat→Int):List Event:=
  (List.range (probeN W H)).map (fun k=>⟨probeX H k,probeY H k,w k⟩)
def gridBased (old:List Event) (W H:Nat):Prop:=
  ∀ e∈old,∃ i<W,∃ j<H,e.x=(oldX H i:Int)∧e.y=(oldY j:Int)
theorem coverage_actual (old:List Event) (W H:Nat) (w:Nat→Int) (hg:gridBased old W H):
    ∀ a b:Int,∃ e∈probeEvents W H w,∀ f∈old,∀ L B,
      (side f.x e.x L&&side f.y e.y B)=((decide (f.x<a)==L)&&(decide (f.y<b)==B)):=by
  intro a b
  obtain ⟨i,hi,hx⟩:=monotone_cut (fun r=>(oldX H r:Int)) (oldX_mono H) W a
  obtain ⟨j,hj,hy⟩:=monotone_cut (fun r=>(oldY r:Int)) oldY_mono H b
  let k:=i*(H+1)+j
  let e:Event:=⟨probeX H k,probeY H k,w k⟩
  have hk:k<probeN W H:=probe_index W H i j hi hj
  refine ⟨e,List.mem_map.mpr ⟨k,List.mem_range.mpr hk,rfl⟩,?_⟩
  intro f hf L B
  obtain ⟨r,hr,s,hs,hfx,hfy⟩:=hg f hf
  have hxa:f.x<a↔r<i:=by rw [hfx]; exact hx r hr
  have hyb:f.y<b↔s<j:=by rw [hfy]; exact hy s hs
  have hpx:f.x<e.x↔r<i:=by
    rw [hfx]; change (oldX H r:Int)<(probeX H k:Int)↔_
    have h:=probe_gap H i j r hj
    constructor
    · intro hh; by_cases hc:r<i; exact hc
      have h':probeX H k+1<oldX H r:=h.2.1 (by omega)
      omega
    · intro h'; exact_mod_cast h.1 h'
  have hpx':e.x<f.x↔¬r<i:=by
    rw [hfx]; change (probeX H k:Int)<(oldX H r:Int)↔_
    have h:=probe_gap H i j r hj
    constructor
    · intro hh hc; have h':oldX H r<probeX H k:=h.1 hc; omega
    · intro hh; have h':probeX H k+1<oldX H r:=h.2.1 (show i≤r by omega); omega
  have heY:e.y=(2*j+1:Int):=by change (probeY H k:Int)=_; rw [(probe_coord H i j hj).2]; omega
  have hpy:f.y<e.y↔s<j:=by rw [hfy,heY]; unfold oldY; omega
  have hpy':e.y<f.y↔¬s<j:=by rw [hfy,heY]; unfold oldY; omega
  have hL:side f.x e.x L=(decide (f.x<a)==L):=by
    cases L with
    | false=>apply Bool.eq_iff_iff.mpr; simp [side,hpx',hxa]
    | true=>apply Bool.eq_iff_iff.mpr; simp [side,hpx,hxa]
  have hB:side f.y e.y B=(decide (f.y<b)==B):=by
    cases B with
    | false=>apply Bool.eq_iff_iff.mpr; simp [side,hpy',hyb]
    | true=>apply Bool.eq_iff_iff.mpr; simp [side,hpy,hyb]
  rw [hL,hB]
#print axioms coverage_actual
end StrictGuard2

namespace StrictGuard2
def guardEvents (W H:Nat) (y:Int) (w:Nat→Int):List Event:=
  (List.range (2*probeN W H)).map (fun k=>⟨guardX H k,y,w k⟩)
def guardRoster (W H:Nat):List Int:=
  (List.range (2*probeN W H)).map (fun k=>(guardX H k:Int))
theorem probe_decode (W H k:Nat) (hk:k<probeN W H):
    k=(k/(H+1))*(H+1)+k%(H+1)∧k/(H+1)≤W∧k%(H+1)≤H:=by
  have h:=Nat.div_add_mod k (H+1)
  rw [Nat.mul_comm (H+1)] at h
  have h2: k/(H+1)<W+1:=(Nat.div_lt_iff_lt_mul (by omega)).mpr hk
  have h3:=Nat.mod_lt k (show 0<H+1 by omega)
  omega
theorem probe_old_disjoint (old:List Event) (W H:Nat) (_w:Nat→Int) (hg:gridBased old W H)
    (k:Nat) (hk:k<probeN W H) (f:Event) (hf:f∈old):f.x≠(probeX H k:Int):=by
  obtain ⟨r,hr,s,hs,hfx,hfy⟩:=hg f hf
  obtain ⟨he,hi,hj⟩:=probe_decode W H k hk
  have h:=probe_gap H (k/(H+1)) (k%(H+1)) r hj
  rw [←he] at h
  rw [hfx]
  by_cases hh:r<k/(H+1)
  · have h':=h.1 hh; omega
  · have h':=h.2.1 (by omega); omega
theorem probe_sorted (W H:Nat) (w:Nat→Int):
    (probeEvents W H w).Pairwise (fun e f=>e.x<f.x):=by
  unfold probeEvents
  rw [List.pairwise_map]
  apply List.Pairwise.imp _ List.pairwise_lt_range
  intro a b hab
  have h:=probeX_sep H a b hab
  change (probeX H a:Int)<(probeX H b:Int)
  omega
theorem probe_nodup (W H:Nat) (w:Nat→Int):(probeEvents W H w).Nodup:=by
  rw [List.nodup_iff_pairwise_ne]
  apply List.Pairwise.imp _ (probe_sorted W H w)
  intro a b h; intro he; rw [he] at h; omega
theorem probe_unique_x (W H:Nat) (w:Nat→Int) (e f:Event) (he:e∈probeEvents W H w) (hf:f∈probeEvents W H w) (hx:f.x=e.x):f=e:=by
  obtain ⟨k,hk,rfl⟩:=List.mem_map.mp he
  obtain ⟨l,hl,rfl⟩:=List.mem_map.mp hf
  change (probeX H l:Int)=(probeX H k:Int) at hx
  have hkl:k=l:=by
    by_cases hh:k<l
    · have hp:=probeX_sep H k l hh; omega
    · by_cases hh':l<k
      · have hp:=probeX_sep H l k hh'; omega
      · omega
  rw [hkl]
theorem old_probes_nodup (old:List Event) (W H:Nat) (w:Nat→Int) (hg:gridBased old W H) (hn:old.Nodup):
    (old++probeEvents W H w).Nodup:=by
  rw [List.nodup_append]
  refine ⟨hn,probe_nodup _ _ _,?_⟩
  intro a ha b hb he
  obtain ⟨k,hk,rfl⟩:=List.mem_map.mp hb
  exact probe_old_disjoint old W H w hg k (List.mem_range.mp hk) a ha (congrArg Event.x he)
theorem old_probe_unique (old:List Event) (W H:Nat) (w:Nat→Int) (hg:gridBased old W H)
    (e:Event) (he:e∈probeEvents W H w) (f:Event) (hf:f∈old++probeEvents W H w) (hx:f.x=e.x):f=e:=by
  rcases List.mem_append.mp hf with hf|hf
  · obtain ⟨k,hk,rfl⟩:=List.mem_map.mp he
    exact False.elim (probe_old_disjoint old W H w hg k (List.mem_range.mp hk) f hf hx)
  · exact probe_unique_x _ _ _ _ _ he hf hx
theorem probe_y_bounds (W H:Nat) (w:Nat→Int) (e:Event) (he:e∈probeEvents W H w):
    0<e.y∧e.y<(2*H+4:Int):=by
  obtain ⟨k,hk,rfl⟩:=List.mem_map.mp he
  have h:=Nat.mod_lt k (show 0<H+1 by omega)
  have hnat:0<probeY H k∧probeY H k<2*H+4:=by unfold probeY; omega
  change 0<(probeY H k:Int)∧(probeY H k:Int)<(2*H+4:Int)
  constructor <;> omega
theorem grid_y_bounds (old:List Event) (W H:Nat) (hg:gridBased old W H) (e:Event) (he:e∈old):
    0<e.y∧e.y<(2*H+4:Int):=by
  obtain ⟨i,hi,j,hj,hx,hy⟩:=hg e he
  rw [hy]; unfold oldY; omega
theorem guard_y (W H:Nat) (y:Int) (w:Nat→Int) (e:Event) (he:e∈guardEvents W H y w):e.y=y:=by
  obtain ⟨k,hk,rfl⟩:=List.mem_map.mp he; rfl
theorem guard_sorted (W H:Nat) (y:Int) (w:Nat→Int):
    (guardEvents W H y w).Pairwise (fun e f=>e.x<f.x):=by
  unfold guardEvents
  rw [List.pairwise_map]
  apply List.Pairwise.imp _ List.pairwise_lt_range
  intro a b h
  have hh:=guardX_strict H a b h
  change (guardX H a:Int)<(guardX H b:Int)
  omega
theorem guard_len (W H:Nat) (y:Int) (w:Nat→Int):2≤(guardEvents W H y w).length:=by
  have h:0<probeN W H:=Nat.mul_pos (by omega) (by omega)
  simp [guardEvents]; omega
theorem guard_x_mem (W H:Nat) (y:Int) (w:Nat→Int) (e:Event) (he:e∈guardEvents W H y w):
    e.x∈guardRoster W H:=by
  obtain ⟨k,hk,rfl⟩:=List.mem_map.mp he
  exact List.mem_map.mpr ⟨k,hk,rfl⟩
theorem guard_cover (W H:Nat) (y:Int) (w:Nat→Int) (a:Int) (ha:a∈guardRoster W H):
    ∃ e∈guardEvents W H y w,e.x=a:=by
  obtain ⟨k,hk,rfl⟩:=List.mem_map.mp ha
  exact ⟨⟨guardX H k,y,w k⟩,List.mem_map.mpr ⟨k,hk,rfl⟩,rfl⟩
theorem probe_roster (W H:Nat) (w:Nat→Int) (e:Event) (he:e∈probeEvents W H w):
    e.x∈guardRoster W H∧e.x+1∈guardRoster W H:=by
  obtain ⟨k,hk,rfl⟩:=List.mem_map.mp he
  have hk':k<probeN W H:=List.mem_range.mp hk
  constructor
  · apply List.mem_map.mpr
    refine ⟨2*k+0,List.mem_range.mpr (by omega),?_⟩
    change (guardX H (2*k+0):Int)=(probeX H k:Int)
    rw [guard_x_at H k 0 (by decide),Nat.add_zero]
  · apply List.mem_map.mpr
    refine ⟨2*k+1,List.mem_range.mpr (by omega),?_⟩
    change (guardX H (2*k+1):Int)=(probeX H k:Int)+1
    rw [guard_x_at H k 1 (by decide)]
    omega
theorem probe_event_even (W H:Nat) (w:Nat→Int) (h:∀ k,w k%2=0) (e:Event) (he:e∈probeEvents W H w):e.w%2=0:=by
  obtain ⟨k,hk,rfl⟩:=List.mem_map.mp he; exact h k
theorem guard_event_even (W H:Nat) (y:Int) (w:Nat→Int) (h:∀ k,w k%2=0) (e:Event) (he:e∈guardEvents W H y w):e.w%2=0:=by
  obtain ⟨k,hk,rfl⟩:=List.mem_map.mp he; exact h k
def guardedCloud (old:List Event) (W H:Nat) (p b u v:Nat→Int):List Event:=
  old++probeEvents W H p++guardEvents W H 0 b++guardEvents W H (2*H+4) u++guardEvents W H (2*H+5) v
theorem concrete_guarded_cap (old:List Event) (W H:Nat) (p b u v:Nat→Int)
    (hg:gridBased old W H) (hn:old.Nodup) (hOld:∀ a L,xs old a L%2=0)
    (hp:∀ k,p k%2=0) (hb:∀ k,b k%2=0) (hu:∀ k,u k%2=0) (hv:∀ k,v k%2=0):
    anchorCap (guardedCloud old W H p b u v)↔
      fullCap old∧(∀ e∈probeEvents W H p,e.w=0)∧(∀ e∈guardEvents W H 0 b,e.w=0)∧
      (∀ e∈guardEvents W H (2*H+4) u,e.w=0)∧(∀ e∈guardEvents W H (2*H+5) v,e.w=0):=by
  unfold guardedCloud
  apply guarded_cap old (probeEvents W H p) (guardEvents W H 0 b) (guardEvents W H (2*H+4) u) (guardEvents W H (2*H+5) v) (guardRoster W H) 0 (2*H+4) (2*H+5)
  · omega
  · omega
  · intro e he; rcases List.mem_append.mp he with he|he
    · exact grid_y_bounds _ _ _ hg _ he
    · exact probe_y_bounds _ _ _ _ he
  · exact guard_y _ _ _ _
  · exact guard_y _ _ _ _
  · exact guard_y _ _ _ _
  · exact fun a _ L=>hOld a L
  · exact probe_event_even _ _ _ hp
  · exact guard_event_even _ _ _ _ hb
  · exact guard_event_even _ _ _ _ hu
  · exact guard_event_even _ _ _ _ hv
  · exact guard_sorted _ _ _ _
  · exact guard_sorted _ _ _ _
  · exact guard_sorted _ _ _ _
  · exact guard_len _ _ _ _
  · exact guard_len _ _ _ _
  · exact guard_len _ _ _ _
  · exact guard_x_mem _ _ _ _
  · exact guard_x_mem _ _ _ _
  · exact guard_x_mem _ _ _ _
  · exact guard_cover _ _ _ _
  · exact guard_cover _ _ _ _
  · exact guard_cover _ _ _ _
  · exact old_probes_nodup _ _ _ _ hg hn
  · exact old_probe_unique _ _ _ _ hg
  · exact probe_roster _ _ _
  · exact coverage_actual _ _ _ _ hg
#print axioms probe_old_disjoint
#print axioms old_probes_nodup
#print axioms guard_sorted
#print axioms concrete_guarded_cap
end StrictGuard2

namespace StrictGuard2
abbrev Pair := Bool×Bool
def sign (b:Bool):Int:=if b then 1 else -1
def pairWeight (p:Pair):Int:=sign p.1+sign p.2
theorem pair_even (p:Pair):pairWeight p%2=0:=by obtain ⟨a,b⟩:=p; cases a <;> cases b <;> decide
theorem pair_zero_iff (p:Pair):pairWeight p=0↔p.1≠p.2:=by obtain ⟨a,b⟩:=p; cases a <;> cases b <;> decide
def expandPair (e:Event) (p:Pair):List Event:=[⟨e.x,e.y,sign p.1⟩,⟨e.x,e.y,sign p.2⟩]
def weightedPair (e:Event) (p:Pair):Event:=⟨e.x,e.y,pairWeight p⟩
def expandAll (l:List (Event×Pair)):List Event:=l.flatMap (fun p=>expandPair p.1 p.2)
def weightedAll (l:List (Event×Pair)):List Event:=l.map (fun p=>weightedPair p.1 p.2)
theorem quad_expandPair (e:Event) (p:Pair) (a b:Int) (L B:Bool):
    quad (expandPair e p) a b L B=quad [weightedPair e p] a b L B:=by
  unfold quad expandPair weightedPair
  rw [fs_cons,fs_cons,fs_cons]
  cases hz:side e.x a L&&side e.y b B <;> simp [fs,pairWeight]
theorem quad_expandAll (l:List (Event×Pair)) (a b:Int) (L B:Bool):
    quad (expandAll l) a b L B=quad (weightedAll l) a b L B:=by
  induction l with
  | nil=>rfl
  | cons x l ih=>
    change quad (expandPair x.1 x.2++expandAll l) a b L B=quad ([weightedPair x.1 x.2]++weightedAll l) a b L B
    rw [quad_append,quad_append,quad_expandPair,ih]
theorem expand_coords (l:List (Event×Pair)):
    (∀ e∈expandAll l,∃ f∈weightedAll l,e.x=f.x∧e.y=f.y)∧
    (∀ f∈weightedAll l,∃ e∈expandAll l,e.x=f.x∧e.y=f.y):=by
  constructor
  · intro e he
    obtain ⟨p,hp,h⟩:=List.mem_flatMap.mp he
    refine ⟨weightedPair p.1 p.2,List.mem_map.mpr ⟨p,hp,rfl⟩,?_⟩
    simp [expandPair] at h
    rcases h with rfl|rfl <;> simp [weightedPair]
  · intro f hf
    obtain ⟨p,hp,rfl⟩:=List.mem_map.mp hf
    exact ⟨⟨p.1.x,p.1.y,sign p.2.1⟩,List.mem_flatMap.mpr ⟨p,hp,by simp [expandPair]⟩,rfl,rfl⟩
theorem literal_to_weighted_cap (old:List Event) (l:List (Event×Pair)):
    anchorCap (old++expandAll l)↔anchorCap (old++weightedAll l):=by
  obtain ⟨h1,h2⟩:=expand_coords l
  constructor
  · intro hc e he L B
    rcases List.mem_append.mp he with he|he
    · have h:=hc e (List.mem_append.mpr (Or.inl he)) L B
      rw [quad_append,quad_expandAll,←quad_append] at h
      exact h
    · obtain ⟨f,hf,hx,hy⟩:=h2 e he
      have h:=hc f (List.mem_append.mpr (Or.inr hf)) L B
      rw [quad_append,quad_expandAll,←quad_append,hx,hy] at h; exact h
  · intro hc e he L B
    rcases List.mem_append.mp he with he|he
    · have h:=hc e (List.mem_append.mpr (Or.inl he)) L B
      rw [quad_append,←quad_expandAll,←quad_append] at h; exact h
    · obtain ⟨f,hf,hx,hy⟩:=h1 e he
      have h:=hc f (List.mem_append.mpr (Or.inr hf)) L B
      rw [quad_append,←quad_expandAll,←quad_append,←hx,←hy] at h; exact h
def sides:List Bool:=[false,true]
def absScore (l:List Event) (e:Event):Nat:=
  ((sides.flatMap (fun L=>sides.map (fun B=>(quad l e.x e.y L B).natAbs))).max?).getD 0
def groupMax (l:List Event) (c:Int):Nat:=
  (((l.filter (fun e=>decide (e.w=c))).map (absScore l)).max?).getD 0
def groupScore (l:List Event):Nat:=groupMax l 1+groupMax l (-1)
def dummy (a b c d:Bool):List Event:=
  [⟨0,0,sign a⟩,⟨1,2,sign b⟩,⟨2,3,sign c⟩,⟨3,1,sign d⟩]
def dummyMask (a b c d:Bool):Nat:=a.toNat+2*b.toNat+4*c.toNat+8*d.toNat
theorem dummy_lookup (a b c d:Bool) (h:a.toNat+b.toNat+c.toNat+d.toNat=2):
    (groupScore (dummy a b c d)<3↔dummyMask a b c d=5∨dummyMask a b c d=10):=by
  cases a <;> cases b <;> cases c <;> cases d <;> simp at h <;> decide
theorem dummy_observed_score:groupMax (dummy false false true true) 1=2∧groupMax (dummy false false true true) (-1)=1:=by decide
#print axioms literal_to_weighted_cap
#print axioms dummy_lookup
#print axioms dummy_observed_score
end StrictGuard2

namespace StrictGuard2
def probePairs (W H:Nat) (p:Nat→Pair):List (Event×Pair):=
  (List.range (probeN W H)).map (fun k=>(⟨probeX H k,probeY H k,0⟩,p k))
def guardPairs (W H:Nat) (y:Int) (p:Nat→Pair):List (Event×Pair):=
  (List.range (2*probeN W H)).map (fun k=>(⟨guardX H k,y,0⟩,p k))
def allPadPairs (W H:Nat) (p b u v:Nat→Pair):List (Event×Pair):=
  probePairs W H p++guardPairs W H 0 b++guardPairs W H (2*H+4) u++guardPairs W H (2*H+5) v
def literalGuardedCloud (old:List Event) (W H:Nat) (p b u v:Nat→Pair):List Event:=old++expandAll (allPadPairs W H p b u v)
theorem weighted_probePairs (W H:Nat) (p:Nat→Pair):
    weightedAll (probePairs W H p)=probeEvents W H (fun k=>pairWeight (p k)):=by
  simp [weightedAll,probePairs,probeEvents,List.map_map,Function.comp_def,weightedPair]
theorem weighted_guardPairs (W H:Nat) (y:Int) (p:Nat→Pair):
    weightedAll (guardPairs W H y p)=guardEvents W H y (fun k=>pairWeight (p k)):=by
  simp [weightedAll,guardPairs,guardEvents,List.map_map,Function.comp_def,weightedPair]
theorem weighted_allPadPairs (W H:Nat) (p b u v:Nat→Pair):
    weightedAll (allPadPairs W H p b u v)=
      probeEvents W H (fun k=>pairWeight (p k))++guardEvents W H 0 (fun k=>pairWeight (b k))++
      guardEvents W H (2*H+4) (fun k=>pairWeight (u k))++guardEvents W H (2*H+5) (fun k=>pairWeight (v k)):=by
  unfold allPadPairs
  change (weightedAll (probePairs W H p++guardPairs W H 0 b++guardPairs W H (2*H+4) u++guardPairs W H (2*H+5) v))=_
  have h:∀ a b:List (Event×Pair),weightedAll (a++b)=weightedAll a++weightedAll b:=by intros; exact List.map_append
  rw [h,h,h,weighted_probePairs,weighted_guardPairs,weighted_guardPairs,weighted_guardPairs]
theorem probe_zero_pairs (W H:Nat) (p:Nat→Pair):
    (∀ e∈probeEvents W H (fun k=>pairWeight (p k)),e.w=0)↔∀ k<probeN W H,(p k).1≠(p k).2:=by
  constructor
  · intro h k hk
    have h0:=h ⟨probeX H k,probeY H k,pairWeight (p k)⟩ (List.mem_map.mpr ⟨k,List.mem_range.mpr hk,rfl⟩)
    exact (pair_zero_iff _).mp h0
  · intro h e he
    obtain ⟨k,hk,rfl⟩:=List.mem_map.mp he
    exact (pair_zero_iff _).mpr (h k (List.mem_range.mp hk))
theorem guard_zero_pairs (W H:Nat) (y:Int) (p:Nat→Pair):
    (∀ e∈guardEvents W H y (fun k=>pairWeight (p k)),e.w=0)↔∀ k<2*probeN W H,(p k).1≠(p k).2:=by
  constructor
  · intro h k hk
    have h0:=h ⟨guardX H k,y,pairWeight (p k)⟩ (List.mem_map.mpr ⟨k,List.mem_range.mpr hk,rfl⟩)
    exact (pair_zero_iff _).mp h0
  · intro h e he
    obtain ⟨k,hk,rfl⟩:=List.mem_map.mp he
    exact (pair_zero_iff _).mpr (h k (List.mem_range.mp hk))
theorem literal_guarded_cap (old:List Event) (W H:Nat) (p b u v:Nat→Pair)
    (hg:gridBased old W H) (hn:old.Nodup) (hOld:∀ a L,xs old a L%2=0):
    anchorCap (literalGuardedCloud old W H p b u v)↔
      fullCap old∧(∀ k<probeN W H,(p k).1≠(p k).2)∧
      (∀ k<2*probeN W H,(b k).1≠(b k).2)∧(∀ k<2*probeN W H,(u k).1≠(u k).2)∧(∀ k<2*probeN W H,(v k).1≠(v k).2):=by
  rw [literalGuardedCloud,literal_to_weighted_cap,weighted_allPadPairs]
  simp only [←List.append_assoc]
  change anchorCap (guardedCloud old W H (fun k=>pairWeight (p k)) (fun k=>pairWeight (b k)) (fun k=>pairWeight (u k)) (fun k=>pairWeight (v k)))↔_
  rw [concrete_guarded_cap _ _ _ _ _ _ _ hg hn hOld (fun k=>pair_even _) (fun k=>pair_even _) (fun k=>pair_even _) (fun k=>pair_even _),
    probe_zero_pairs,guard_zero_pairs,guard_zero_pairs,guard_zero_pairs]
theorem pad_pairs_len (W H:Nat) (p b u v:Nat→Pair):(allPadPairs W H p b u v).length=7*probeN W H:=by
  simp [allPadPairs,probePairs,guardPairs]; omega
theorem expandAll_length (l:List (Event×Pair)):(expandAll l).length=2*l.length:=by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    change (expandPair a.1 a.2++expandAll l).length=2*(l.length+1)
    rw [List.length_append,ih]; simp [expandPair]; omega
theorem literal_guarded_len (old:List Event) (W H:Nat) (p b u v:Nat→Pair):
    (literalGuardedCloud old W H p b u v).length=old.length+14*probeN W H:=by
  rw [literalGuardedCloud,List.length_append,expandAll_length,pad_pairs_len]; omega
#print axioms literal_guarded_cap
#print axioms literal_guarded_len
end StrictGuard2

namespace StrictGuard2
theorem maxD_le (l:List Nat) (k:Nat):l.max?.getD 0≤k↔∀ a∈l,a≤k:=by
  cases h:l.max? with
  | none => have hh:=List.max?_eq_none_iff.mp h; simp [hh]
  | some a =>
    obtain ⟨ha,hm⟩:=List.max?_eq_some_iff.mp h
    simp only [Option.getD_some]
    exact ⟨fun hk b hb=>Nat.le_trans (hm b hb) hk,fun hk=>hk a ha⟩
theorem absScore_le (l:List Event) (e:Event) (k:Nat):absScore l e≤k↔∀ L B,(quad l e.x e.y L B).natAbs≤k:=by
  unfold absScore
  rw [maxD_le]
  constructor
  · intro h L B
    apply h
    exact List.mem_flatMap.mpr ⟨L,by cases L <;> decide,List.mem_map.mpr ⟨B,by cases B <;> decide,rfl⟩⟩
  · intro h a ha
    obtain ⟨L,hL,hb⟩:=List.mem_flatMap.mp ha
    obtain ⟨B,hB,rfl⟩:=List.mem_map.mp hb
    exact h L B
theorem groupMax_le (l:List Event) (c:Int) (k:Nat):groupMax l c≤k↔
    ∀ e∈l,e.w=c→∀ L B,(quad l e.x e.y L B).natAbs≤k:=by
  unfold groupMax
  rw [maxD_le]
  constructor
  · intro h e he hw
    apply (absScore_le _ _ _).mp
    apply h
    exact List.mem_map.mpr ⟨e,List.mem_filter.mpr ⟨he,by simp [hw]⟩,rfl⟩
  · intro h a ha
    obtain ⟨e,he,rfl⟩:=List.mem_map.mp ha
    obtain ⟨he,hw⟩:=List.mem_filter.mp he
    exact (absScore_le _ _ _).mpr (h e he (of_decide_eq_true hw))
theorem groupCap_floor (l:List Event) (hs:∀ e∈l,e.w=1∨e.w= -1)
    (hp:1≤groupMax l 1) (hm:1≤groupMax l (-1)):
    groupScore l<3↔anchorCap l:=by
  constructor
  · intro h e he L B
    unfold groupScore at h
    rcases hs e he with hsign|hsign
    · have h1:groupMax l 1≤1:=by omega
      have hh:=(groupMax_le _ _ _).mp h1 e he hsign L B
      unfold cap; omega
    · have h1:groupMax l (-1)≤1:=by omega
      have hh:=(groupMax_le _ _ _).mp h1 e he hsign L B
      unfold cap; omega
  · intro h
    have h1:groupMax l 1≤1:=(groupMax_le _ _ _).mpr (by intro e he _ L B; have hh:=h e he L B; unfold cap at hh; omega)
    have h2:groupMax l (-1)≤1:=(groupMax_le _ _ _).mpr (by intro e he _ L B; have hh:=h e he L B; unfold cap at hh; omega)
    unfold groupScore; omega
theorem total_append (l r:List Event):total (l++r)=total l+total r:=by simp [total,List.sum_append]
theorem total_bounds_parity (l:List Event) (hs:∀ e∈l,e.w=1∨e.w= -1):
    -(l.length:Int)≤total l∧total l≤l.length∧total l%2=(l.length:Int)%2:=by
  induction l with
  | nil=>decide
  | cons e l ih=>
    have hh:=ih (fun a ha=>hs a (by simp [ha]))
    have he:=hs e (by simp)
    simp [total] at *
    omega
theorem sep_quad (l:List Event) (a b:Int) (L B:Bool) (h:∀ e∈l,e.x<a∧e.y<b):
    quad l a b L B=if L&&B then total l else 0:=by
  unfold quad
  rw [fs_congr l _ (fun _=>L&&B) (by
    intro e he
    obtain ⟨hx,hy⟩:=h e he
    have hx':¬a<e.x:=by omega
    have hy':¬b<e.y:=by omega
    cases L <;> cases B <;> simp [side,hx,hy,hx',hy'])]
  cases hq:L&&B
  · exact fs_false l
  · apply fs_all; intros; rfl
theorem sep_quad_above (l:List Event) (a b:Int) (L B:Bool) (h:∀ e∈l,a<e.x∧b<e.y):
    quad l a b L B=if !L&& !B then total l else 0:=by
  unfold quad
  rw [fs_congr l _ (fun _=> !L&& !B) (by
    intro e he
    obtain ⟨hx,hy⟩:=h e he
    have hx':¬e.x<a:=by omega
    have hy':¬e.y<b:=by omega
    cases L <;> cases B <;> simp [side,hx,hy,hx',hy'])]
  cases hq:(!L&& !B)
  · exact fs_false l
  · apply fs_all; intros; rfl
#print axioms groupCap_floor
#print axioms total_bounds_parity
#print axioms sep_quad
#print axioms sep_quad_above
end StrictGuard2

namespace StrictGuard2
def anti (a b:Event):Prop:=a.x<b.x∧b.y<a.y
def filler (box:Int) (F:Nat) (s:Nat→Bool):List Event:=
  (List.range F).map (fun (i:Nat)=>⟨box+(i:Int),box+(F-1-i:Nat),sign (s i)⟩)
theorem filler_anti (box:Int) (F:Nat) (s:Nat→Bool):(filler box F s).Pairwise anti:=by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  have hi':i<F:=by simpa [filler] using hi
  have hj':j<F:=by simpa [filler] using hj
  simp [filler,anti,List.getElem_range]
  omega
theorem filler_props (box:Int) (F:Nat) (s:Nat→Bool):
    (filler box F s).length=F∧∀ e∈filler box F s,box≤e.x∧box≤e.y∧(e.w=1∨e.w= -1):=by
  constructor
  · simp [filler]
  · intro e he
    obtain ⟨i,hi,rfl⟩:=List.mem_map.mp he
    cases s i <;> simp [sign] <;> omega
theorem anti_quad_before (l:List Event) (e:Event) (L B:Bool) (h:∀ a∈l,anti a e):
    quad l e.x e.y L B=if L&& !B then total l else 0:=by
  unfold quad
  rw [fs_congr l _ (fun _=>L&& !B) (by
    intro a ha
    obtain ⟨hx,hy⟩:=h a ha
    have hx':¬e.x<a.x:=by omega
    have hy':¬a.y<e.y:=by omega
    cases L <;> cases B <;> simp [side,hx,hy,hx',hy'])]
  cases hq:(L&& !B)
  · exact fs_false l
  · apply fs_all; intros; rfl
theorem anti_quad_after (l:List Event) (e:Event) (L B:Bool) (h:∀ a∈l,anti e a):
    quad l e.x e.y L B=if !L&&B then total l else 0:=by
  unfold quad
  rw [fs_congr l _ (fun _=> !L&&B) (by
    intro a ha
    obtain ⟨hx,hy⟩:=h a ha
    have hx':¬a.x<e.x:=by omega
    have hy':¬e.y<a.y:=by omega
    cases L <;> cases B <;> simp [side,hx,hy,hx',hy'])]
  cases hq:(!L&&B)
  · exact fs_false l
  · apply fs_all; intros; rfl
theorem anti_split_quad (pre post:List Event) (e:Event) (L B:Bool) (h:(pre++e::post).Pairwise anti):
    quad (pre++e::post) e.x e.y L B=(if L&& !B then total pre else 0)+(if !L&&B then total post else 0):=by
  obtain ⟨_,hR,hcross⟩:=List.pairwise_append.mp h
  have hpre:∀ a∈pre,anti a e:=fun a ha=>hcross a ha e (by simp)
  have hpost:∀ a∈post,anti e a:=(List.pairwise_cons.mp hR).1
  rw [show pre++e::post=(pre++[e])++post by simp [List.append_assoc]]
  rw [quad_append,quad_append,anti_quad_before _ _ _ _ hpre,anti_quad_after _ _ _ _ hpost]
  have hz:quad [e] e.x e.y L B=0:=by unfold quad; cases L <;> cases B <;> simp [fs,side]
  rw [hz]; omega
theorem anti_nonzero (old f:List Event) (hsep:∀ a∈old,∀ b∈f,a.x<b.x∧a.y<b.y)
    (ha:f.Pairwise anti) (hs:∀ e∈f,e.w=1∨e.w= -1) (heven:f.length%2=0) (e:Event) (he:e∈f):
    ∃ L B,1≤(quad (old++f) e.x e.y L B).natAbs:=by
  obtain ⟨pre,post,rfl⟩:=List.mem_iff_append.mp he
  have hp:=total_bounds_parity pre (by intro a ha; exact hs a (by simp [ha]))
  have hq:=total_bounds_parity post (by intro a ha; exact hs a (by simp [ha]))
  have hlen:(pre.length+post.length)%2=1:=by simp at heven; omega
  have hbelow:∀ a∈old,a.x<e.x∧a.y<e.y:=fun a h=>hsep a h e (by simp)
  by_cases hz:total pre=0
  · refine ⟨false,true,?_⟩
    rw [quad_append,sep_quad _ _ _ _ _ hbelow,anti_split_quad _ _ _ _ _ ha]
    simp
    omega
  · refine ⟨true,false,?_⟩
    rw [quad_append,sep_quad _ _ _ _ _ hbelow,anti_split_quad _ _ _ _ _ ha]
    simp
    omega
theorem total_const (l:List Event) (c:Int) (h:∀ e∈l,e.w=c):total l=l.length*c:=by
  induction l with
  | nil=>simp [total]
  | cons e l ih=>
    have hh:=ih (by intro a ha; exact h a (by simp [ha]))
    have he:=h e (by simp)
    simp [total] at *
    rw [he,hh,Int.add_mul]; omega
theorem filler_both_signs (old f:List Event) (hOld:∀ e∈old,e.w=1∨e.w= -1) (hF:∀ e∈f,e.w=1∨e.w= -1)
    (hl:old.length<f.length) (hbal:total (old++f)=0):
    (∃ e∈f,e.w=1)∧(∃ e∈f,e.w= -1):=by
  rw [total_append] at hbal
  have hb:=total_bounds_parity old hOld
  constructor
  · by_cases h:∃ e∈f,e.w=1
    · exact h
    · have hh:∀ e∈f,e.w= -1:=by intro e he; rcases hF e he with hh|hh; exact False.elim (h ⟨e,he,hh⟩); exact hh
      have hz:=total_const f (-1) hh
      simp at hz; omega
  · by_cases h:∃ e∈f,e.w= -1
    · exact h
    · have hh:∀ e∈f,e.w=1:=by intro e he; rcases hF e he with hh|hh; exact hh; exact False.elim (h ⟨e,he,hh⟩)
      have hz:=total_const f 1 hh
      simp at hz; omega
theorem antichain_group_cap (old f:List Event) (hsep:∀ a∈old,∀ b∈f,a.x<b.x∧a.y<b.y)
    (ha:f.Pairwise anti) (hOld:∀ e∈old,e.w=1∨e.w= -1) (hF:∀ e∈f,e.w=1∨e.w= -1)
    (heven:f.length%2=0) (hl:old.length<f.length) (hbal:total (old++f)=0):
    groupScore (old++f)<3↔anchorCap (old++f):=by
  obtain ⟨⟨p,hp,hw⟩,⟨q,hq,hz⟩⟩:=filler_both_signs old f hOld hF hl hbal
  have floor:∀ e∈f,1≤groupMax (old++f) e.w:=by
    intro e he
    obtain ⟨L,B,h⟩:=anti_nonzero old f hsep ha hF heven e he
    by_cases hh:1≤groupMax (old++f) e.w
    · exact hh
    · have h0:= (groupMax_le (old++f) e.w 0).mp (by omega) e (List.mem_append.mpr (Or.inr he)) rfl L B
      omega
  apply groupCap_floor
  · intro e he; rcases List.mem_append.mp he with he|he; exact hOld e he; exact hF e he
  · simpa [hw] using floor p hp
  · simpa [hz] using floor q hq
#print axioms filler_anti
#print axioms anti_split_quad
#print axioms anti_nonzero
#print axioms antichain_group_cap
end StrictGuard2

namespace StrictGuard2
def pairZero : List Event→Prop
  | []=>True
  | [_]=>False
  | a::b::l=>a.w+b.w=0∧pairZero l
def prefCap (l:List Event):Prop:=∀ k≤l.length,cap (total (l.take k))
theorem total_cons (e:Event) (l:List Event):total (e::l)=e.w+total l:=by simp [total]
theorem pref_pairs_iff (l:List Event) (hs:∀ e∈l,e.w=1∨e.w= -1):
    (total l=0∧prefCap l)↔pairZero l:=by
  match l with
  | []=>simp [pairZero,prefCap,total,cap]
  | [a]=>
    have ha:=hs a (by simp)
    simp [pairZero,total]
    omega
  | a::b::l=>
    have ha:=hs a (by simp)
    have hb:=hs b (by simp)
    have hl:∀ e∈l,e.w=1∨e.w= -1:=by intro e he; exact hs e (by simp [he])
    constructor
    · rintro ⟨ht,hc⟩
      have h2:=hc 2 (by simp)
      simp [total,cap] at h2
      have hAB:a.w+b.w=0:=by omega
      simp only [pairZero]
      refine ⟨hAB,(pref_pairs_iff l hl).mp ⟨?_,?_⟩⟩
      · rw [total_cons,total_cons] at ht; omega
      · intro k hk
        have h:=hc (k+2) (by simp; omega)
        rw [show k+2=(k+1)+1 by omega,List.take_succ_cons,List.take_succ_cons,total_cons,total_cons] at h
        unfold cap at *; omega
    · rintro ⟨hAB,hPair⟩
      obtain ⟨ht,hc⟩:=(pref_pairs_iff l hl).mpr hPair
      constructor
      · rw [total_cons,total_cons]; omega
      · intro k hk
        cases k with
        | zero=>simp [total,cap]
        | succ k=>
          cases k with
          | zero=>simp [total,cap]; omega
          | succ k=>
            have hh:=hc k (by simp at hk; omega)
            rw [List.take_succ_cons,List.take_succ_cons,total_cons,total_cons]
            unfold cap at *; omega
termination_by l.length
theorem anti_cap_prefix (old f:List Event) (hsep:∀ a∈old,∀ b∈f,a.x<b.x∧a.y<b.y)
    (ha:f.Pairwise anti) (ht:total f=0) (hc:anchorCap (old++f)):prefCap f:=by
  intro k hk
  by_cases hK:k=f.length
  · rw [hK,List.take_length,ht]; simp [cap]
  · have hlt:k<f.length:=by omega
    have hsplit:f=f.take k++f[k]::f.drop (k+1):=by rw [←List.drop_eq_getElem_cons hlt,List.take_append_drop]
    have hmem:f[k]∈f:=List.mem_iff_getElem.mpr ⟨k,hlt,rfl⟩
    have h:=hc f[k] (List.mem_append.mpr (Or.inr hmem)) true false
    rw [quad_append,sep_quad _ _ _ _ _ (fun e he=>hsep e he _ hmem)] at h
    have hh:=anti_split_quad (f.take k) (f.drop (k+1)) f[k] true false (hsplit ▸ ha)
    rw [←hsplit] at hh
    rw [hh] at h
    simpa using h
theorem anti_filler_conditions (old f:List Event) (hsep:∀ a∈old,∀ b∈f,a.x<b.x∧a.y<b.y)
    (ha:f.Pairwise anti) (hOld:∀ e∈old,e.w=1∨e.w= -1) (hF:∀ e∈f,e.w=1∨e.w= -1)
    (heven:f.length%2=0) (hEvenOld:old.length%2=0) (hl:old.length<f.length):
    (total (old++f)=0∧groupScore (old++f)<3)↔(total old=0∧anchorCap old∧pairZero f):=by
  constructor
  · rintro ⟨hbal,hGroup⟩
    have hc:=(antichain_group_cap old f hsep ha hOld hF heven hl hbal).mp hGroup
    obtain ⟨e,he⟩:∃ e∈f,True:=by
      cases hf:f with
      | nil=>simp [hf] at hl
      | cons e l=>exact ⟨e,by simp,trivial⟩
    have h:=hc e (List.mem_append.mpr (Or.inr he.1)) true true
    rw [quad_append,sep_quad _ _ _ _ _ (fun a ha=>hsep a ha e he.1)] at h
    obtain ⟨pre,post,hs⟩:=List.mem_iff_append.mp he.1
    have hh:=anti_split_quad pre post e true true (hs ▸ ha)
    rw [←hs] at hh
    rw [hh] at h
    simp at h
    have hpar:=total_bounds_parity old hOld
    have h0:total old=0:=by unfold cap at h; omega
    rw [total_append,h0] at hbal
    have hf0:total f=0:=by omega
    refine ⟨h0,?_,(pref_pairs_iff f hF).mp ⟨hf0,anti_cap_prefix old f hsep ha hf0 hc⟩⟩
    intro a ha L B
    have hh:=hc a (List.mem_append.mpr (Or.inl ha)) L B
    rw [quad_append,sep_quad_above _ _ _ _ _ (fun e he=>hsep a ha e he),hf0] at hh
    simpa using hh
  · rintro ⟨ho,hc,hpair⟩
    obtain ⟨hf,hpref⟩:=(pref_pairs_iff f hF).mpr hpair
    have hbal:total (old++f)=0:=by rw [total_append,ho,hf]; decide
    refine ⟨hbal,(antichain_group_cap old f hsep ha hOld hF heven hl hbal).mpr ?_⟩
    intro e he L B
    rw [quad_append]
    rcases List.mem_append.mp he with he|he
    · rw [sep_quad_above _ _ _ _ _ (fun a ha=>hsep e he a ha),hf]
      have hh:=hc e he L B
      simpa using hh
    · rw [sep_quad _ _ _ _ _ (fun a ha=>hsep a ha e he),ho]
      obtain ⟨pre,post,hs⟩:=List.mem_iff_append.mp he
      have hh:=anti_split_quad pre post e L B (hs ▸ ha)
      rw [←hs] at hh
      rw [hh]
      have hPre:=hpref pre.length (by rw [hs]; simp)
      rw [hs,List.take_left] at hPre
      have hBoth:=hpref (pre.length+1) (by rw [hs]; simp)
      have htake:(f.take (pre.length+1))=pre++[e]:=by rw [hs,List.take_append,List.take_of_length_le (by omega)]; simp
      rw [htake,total_append] at hBoth
      have hSum:=hf
      rw [hs,total_append,total_cons] at hSum
      rw [show total [e]=e.w by simp [total]] at hBoth
      unfold cap at hPre hBoth ⊢
      cases L <;> cases B <;> simp <;> omega
#print axioms pref_pairs_iff
#print axioms anti_cap_prefix
#print axioms anti_filler_conditions
end StrictGuard2

namespace StrictGuard2
def shiftEvent (t:Int) (e:Event):Event:=⟨e.x+t,e.y+t,e.w⟩
def shift (l:List Event) (t:Int):List Event:=l.map (shiftEvent t)
theorem shift_quad (l:List Event) (t a b:Int) (L B:Bool):
    quad (shift l t) (a+t) (b+t) L B=quad l a b L B:=by
  induction l with
  | nil=>rfl
  | cons e l ih=>
    change fs (shiftEvent t e::shift l t) _=fs (e::l) _
    rw [fs_cons,fs_cons]
    have hx:side (e.x+t) (a+t) L=side e.x a L:=by cases L <;> simp [side]
    have hy:side (e.y+t) (b+t) B=side e.y b B:=by cases B <;> simp [side]
    change (if side (e.x+t) (a+t) L&&side (e.y+t) (b+t) B then e.w else 0)+quad (shift l t) (a+t) (b+t) L B=_
    rw [hx,hy,ih]
    rfl
theorem shift_total (l:List Event) (t:Int):total (shift l t)=total l:=by simp [total,shift,shiftEvent,List.map_map,Function.comp_def]
theorem shift_groupMax (l:List Event) (t c:Int):groupMax (shift l t) c=groupMax l c:=by
  have hh:∀ k,groupMax (shift l t) c≤k↔groupMax l c≤k:=by
    intro k; rw [groupMax_le,groupMax_le]
    constructor
    · intro h e he hw L B
      have hh:=h (shiftEvent t e) (List.mem_map.mpr ⟨e,he,rfl⟩) hw L B
      exact shift_quad l t e.x e.y L B ▸ hh
    · intro h e he hw L B
      obtain ⟨f,hf,rfl⟩:=List.mem_map.mp he
      change (quad (shift l t) (f.x+t) (f.y+t) L B).natAbs≤k
      rw [shift_quad]
      exact h f hf hw L B
  exact Nat.le_antisymm ((hh _).mpr (Nat.le_refl _)) ((hh _).mp (Nat.le_refl _))
theorem shift_anchorCap (l:List Event) (t:Int):anchorCap (shift l t)↔anchorCap l:=by
  constructor
  · intro h e he L B
    have hh:=h (shiftEvent t e) (List.mem_map.mpr ⟨e,he,rfl⟩) L B
    change cap (quad (shift l t) (e.x+t) (e.y+t) L B) at hh
    rwa [shift_quad] at hh
  · intro h e he L B
    obtain ⟨f,hf,rfl⟩:=List.mem_map.mp he
    change cap (quad (shift l t) (f.x+t) (f.y+t) L B)
    rw [shift_quad]; exact h f hf L B
theorem separated_cap (l r:List Event) (hsep:∀ a∈l,∀ b∈r,a.x<b.x∧a.y<b.y) (htl:total l=0) (htr:total r=0):
    anchorCap (l++r)↔anchorCap l∧anchorCap r:=by
  constructor
  · intro h; constructor
    · intro e he L B
      have hh:=h e (List.mem_append.mpr (Or.inl he)) L B
      rw [quad_append,sep_quad_above _ _ _ _ _ (fun a ha=>hsep e he a ha),htr] at hh
      simpa using hh
    · intro e he L B
      have hh:=h e (List.mem_append.mpr (Or.inr he)) L B
      rw [quad_append,sep_quad _ _ _ _ _ (fun a ha=>hsep a ha e he),htl] at hh
      simpa using hh
  · rintro ⟨hl,hr⟩ e he L B
    rw [quad_append]
    rcases List.mem_append.mp he with he|he
    · rw [sep_quad_above _ _ _ _ _ (fun a ha=>hsep e he a ha),htr]
      simpa using hl e he L B
    · rw [sep_quad _ _ _ _ _ (fun a ha=>hsep a ha e he),htl]
      simpa using hr e he L B
theorem separated_groupMax (l r:List Event) (c:Int) (hsep:∀ a∈l,∀ b∈r,a.x<b.x∧a.y<b.y) (htl:total l=0) (htr:total r=0):
    groupMax (l++r) c=max (groupMax l c) (groupMax r c):=by
  have hh:∀ k,groupMax (l++r) c≤k↔max (groupMax l c) (groupMax r c)≤k:=by
    intro k; rw [Nat.max_le,groupMax_le,groupMax_le,groupMax_le]
    constructor
    · intro h; constructor
      · intro e he hw L B
        have hh:=h e (List.mem_append.mpr (Or.inl he)) hw L B
        rw [quad_append,sep_quad_above _ _ _ _ _ (fun a ha=>hsep e he a ha),htr] at hh
        simpa using hh
      · intro e he hw L B
        have hh:=h e (List.mem_append.mpr (Or.inr he)) hw L B
        rw [quad_append,sep_quad _ _ _ _ _ (fun a ha=>hsep a ha e he),htl] at hh
        simpa using hh
    · rintro ⟨hl,hr⟩ e he hw L B
      rw [quad_append]
      rcases List.mem_append.mp he with he|he
      · rw [sep_quad_above _ _ _ _ _ (fun a ha=>hsep e he a ha),htr]
        simpa using hl e he hw L B
      · rw [sep_quad _ _ _ _ _ (fun a ha=>hsep a ha e he),htl]
        simpa using hr e he hw L B
  exact Nat.le_antisymm ((hh _).mpr (Nat.le_refl _)) ((hh _).mp (Nat.le_refl _))
theorem dummy_signs (a b c d:Bool):∀ e∈dummy a b c d,e.w=1∨e.w= -1:=by
  intro e he
  simp [dummy] at he
  rcases he with rfl|rfl|rfl|rfl <;> first | cases a <;> decide | cases b <;> decide | cases c <;> decide | cases d <;> decide
theorem dummy_bal (a b c d:Bool):total (dummy a b c d)=0↔a.toNat+b.toNat+c.toNat+d.toNat=2:=by
  cases a <;> cases b <;> cases c <;> cases d <;> decide
theorem dummy_balanced_cap (a b c d:Bool) (ht:total (dummy a b c d)=0):
    anchorCap (dummy a b c d)↔dummyMask a b c d=5∨dummyMask a b c d=10:=by
  have hm:1≤groupMax (dummy a b c d) 1∧1≤groupMax (dummy a b c d) (-1):=by
    cases a <;> cases b <;> cases c <;> cases d <;> simp [dummy,total,sign] at ht <;> decide
  rw [←groupCap_floor _ (dummy_signs _ _ _ _) hm.1 hm.2,dummy_lookup _ _ _ _ ((dummy_bal _ _ _ _).mp ht)]
#print axioms shift_groupMax
#print axioms shift_anchorCap
#print axioms separated_cap
#print axioms separated_groupMax
#print axioms dummy_balanced_cap
end StrictGuard2

namespace StrictGuard2
def sdummy (t:Int) (a b c d:Bool):List Event:=shift (dummy a b c d) t
theorem sdummy_props (t:Int) (a b c d:Bool):
    (sdummy t a b c d).length=4∧∀ e∈sdummy t a b c d,t≤e.x∧t≤e.y∧(e.w=1∨e.w= -1):=by
  constructor
  · simp [sdummy,shift,dummy]
  · intro e he
    obtain ⟨f,hf,rfl⟩:=List.mem_map.mp he
    have hsign:=dummy_signs a b c d f hf
    have hxy:0≤f.x∧0≤f.y:=by
      simp [dummy] at hf
      rcases hf with rfl|rfl|rfl|rfl <;> simp
    change t≤f.x+t∧t≤f.y+t∧(f.w=1∨f.w= -1)
    exact ⟨by omega,by omega,hsign⟩
theorem sdummy_sw (t:Int) (a b c d:Bool):quad (sdummy t a b c d) t t true true=0:=by
  have h:=shift_quad (dummy a b c d) t 0 0 true true
  simp [dummy,quad,fs,side] at h
  exact h
theorem dummy_split (old:List Event) (t:Int) (a b c d:Bool)
    (hOld:∀ e∈old,e.w=1∨e.w= -1) (hEven:old.length%2=0)
    (hbox:∀ e∈old,e.x<t∧e.y<t):
    (total (old++sdummy t a b c d)=0∧anchorCap (old++sdummy t a b c d))↔
    (total old=0∧anchorCap old∧(dummyMask a b c d=5∨dummyMask a b c d=10)):=by
  have hsep:∀ e∈old,∀ f∈sdummy t a b c d,e.x<f.x∧e.y<f.y:=by
    intro e he f hf
    obtain ⟨hx,hy⟩:=hbox e he
    obtain ⟨hx',hy',_⟩:=(sdummy_props t a b c d).2 f hf
    omega
  constructor
  · rintro ⟨hbal,hc⟩
    let e:Event:=⟨t,t,sign a⟩
    have he:e∈sdummy t a b c d:=by simp [e,sdummy,shift,dummy,shiftEvent]
    have hh:=hc e (List.mem_append.mpr (Or.inr he)) true true
    change cap (quad (old++sdummy t a b c d) t t true true) at hh
    rw [quad_append,sep_quad _ _ _ _ _ hbox,sdummy_sw] at hh
    simp at hh
    have hp:=total_bounds_parity old hOld
    have h0:total old=0:=by unfold cap at hh; omega
    rw [total_append,h0] at hbal
    have hD:total (sdummy t a b c d)=0:=by omega
    obtain ⟨ho,hd⟩:=(separated_cap _ _ hsep h0 hD).mp hc
    have hD':total (dummy a b c d)=0:=by rw [sdummy,shift_total] at hD; exact hD
    refine ⟨h0,ho,(dummy_balanced_cap _ _ _ _ hD').mp ((shift_anchorCap _ _).mp hd)⟩
  · rintro ⟨h0,ho,hm⟩
    have hD:total (dummy a b c d)=0:=by cases a <;> cases b <;> cases c <;> cases d <;> simp [dummyMask] at hm <;> decide
    have ht:total (sdummy t a b c d)=0:=by rw [sdummy,shift_total]; exact hD
    have hcap:anchorCap (sdummy t a b c d):=(shift_anchorCap _ _).mpr ((dummy_balanced_cap _ _ _ _ hD).mpr hm)
    exact ⟨by rw [total_append,h0,ht]; decide,(separated_cap _ _ hsep h0 ht).mpr ⟨ho,hcap⟩⟩
theorem padded_dummy_good (old f:List Event) (t:Int) (a b c d:Bool)
    (hOld:∀ e∈old,e.w=1∨e.w= -1) (hEven:old.length%2=0) (hbox:∀ e∈old,e.x<t∧e.y<t)
    (hsep:∀ e∈old++sdummy t a b c d,∀ g∈f,e.x<g.x∧e.y<g.y)
    (ha:f.Pairwise anti) (hF:∀ e∈f,e.w=1∨e.w= -1) (heven:f.length%2=0) (hl:old.length+4<f.length):
    (total ((old++sdummy t a b c d)++f)=0∧groupScore ((old++sdummy t a b c d)++f)<3)↔
    (total old=0∧anchorCap old∧(dummyMask a b c d=5∨dummyMask a b c d=10)∧pairZero f):=by
  have hs:=sdummy_props t a b c d
  have hS:∀ e∈old++sdummy t a b c d,e.w=1∨e.w= -1:=by
    intro e he; rcases List.mem_append.mp he with he|he; exact hOld e he; exact (hs.2 e he).2.2
  have hE:(old++sdummy t a b c d).length%2=0:=by simp [hs.1]; omega
  have hL:(old++sdummy t a b c d).length<f.length:=by simpa [hs.1] using hl
  rw [anti_filler_conditions _ _ hsep ha hS hF heven hE hL]
  rw [←and_assoc,dummy_split _ _ _ _ _ _ hOld hEven hbox]
  simp only [and_assoc]
theorem antichain_pairs_cap (f:List Event) (ha:f.Pairwise anti) (hF:∀ e∈f,e.w=1∨e.w= -1) (hEven:f.length%2=0) (hPos:0<f.length)
    (hp:pairZero f):anchorCap f:=by
  have h:= (anti_filler_conditions [] f (by simp) ha (by simp) hF hEven (by decide) hPos).mpr ⟨rfl,by simp [anchorCap],hp⟩
  simp at h
  exact (antichain_group_cap [] f (by simp) ha (by simp) hF hEven hPos (by simpa using h.1)).mp (by simpa using h.2)
theorem cap_groupMax_le (l:List Event) (c:Int) (hc:anchorCap l):groupMax l c≤1:=(groupMax_le _ _ _).mpr (by
  intro e he _ L B
  have h:=hc e he L B
  unfold cap at h; omega)
theorem padded_dummy_observed (old f:List Event) (t:Int)
    (hOld:total old=0) (hc:anchorCap old) (hbox:∀ e∈old,e.x<t∧e.y<t)
    (hsep:∀ e∈old++sdummy t false false true true,∀ g∈f,e.x<g.x∧e.y<g.y)
    (ha:f.Pairwise anti) (hF:∀ e∈f,e.w=1∨e.w= -1) (heven:f.length%2=0) (hl:0<f.length) (hp:pairZero f):
    total ((old++sdummy t false false true true)++f)=0∧groupScore ((old++sdummy t false false true true)++f)=3:=by
  have hD:total (sdummy t false false true true)=0:=by rw [sdummy,shift_total]; decide
  have htf:total f=0:=((pref_pairs_iff f hF).mpr hp).1
  have hfc:=antichain_pairs_cap f ha hF heven hl hp
  have hsepD:∀ e∈old,∀ g∈sdummy t false false true true,e.x<g.x∧e.y<g.y:=by
    intro e he g hg
    obtain ⟨hx,hy⟩:=hbox e he
    obtain ⟨hx',hy',_⟩:=(sdummy_props t false false true true).2 g hg
    omega
  have hT:total (old++sdummy t false false true true)=0:=by rw [total_append,hOld,hD]; decide
  refine ⟨by rw [total_append,hT,htf]; decide,?_⟩
  unfold groupScore
  rw [separated_groupMax _ _ _ hsep hT htf,separated_groupMax _ _ _ hsep hT htf,
      separated_groupMax _ _ _ hsepD hOld hD,separated_groupMax _ _ _ hsepD hOld hD]
  simp only [sdummy,shift_groupMax,dummy_observed_score.1,dummy_observed_score.2]
  have hp1:=cap_groupMax_le old 1 hc
  have hm1:=cap_groupMax_le old (-1) hc
  have hp2:=cap_groupMax_le f 1 hfc
  have hm2:=cap_groupMax_le f (-1) hfc
  omega
#print axioms dummy_split
#print axioms padded_dummy_good
#print axioms padded_dummy_observed
end StrictGuard2

namespace StrictGuard2
def cloudBox (W H:Nat):Int:=oldX H W+2*H+10
def padOK (W H:Nat) (p b u v:Nat→Pair):Prop:=
  (∀ k<probeN W H,(p k).1≠(p k).2)∧(∀ k<2*probeN W H,(b k).1≠(b k).2)∧
  (∀ k<2*probeN W H,(u k).1≠(u k).2)∧(∀ k<2*probeN W H,(v k).1≠(v k).2)
theorem probe_box (W H k:Nat) (hk:k<probeN W H):
    (probeX H k:Int)+1<cloudBox W H∧(probeY H k:Int)<cloudBox W H:=by
  obtain ⟨he,hi,hj⟩:=probe_decode W H k hk
  have h:probeX H k+1<oldX H W:=by
    have hh:=(probe_gap H (k/(H+1)) (k%(H+1)) W hj).2.1 hi
    rwa [←he] at hh
  have hy:probeY H k≤2*H+1:=by unfold probeY; omega
  unfold cloudBox
  omega
theorem guard_box (W H k:Nat) (hk:k<2*probeN W H):(guardX H k:Int)<cloudBox W H:=by
  have hh:=probe_box W H (k/2) (by omega)
  unfold guardX
  omega
theorem guarded_box_sign (old:List Event) (W H:Nat) (p b u v:Nat→Pair) (hg:gridBased old W H)
    (hs:∀ e∈old,e.w=1∨e.w= -1):
    ∀ e∈literalGuardedCloud old W H p b u v,e.x<cloudBox W H∧e.y<cloudBox W H∧(e.w=1∨e.w= -1):=by
  intro e he
  rcases List.mem_append.mp he with he|he
  · obtain ⟨i,hi,j,hj,hx,hy⟩:=hg e he
    have hX:=oldX_mono H i W (by omega)
    have hY:=grid_y_bounds old W H hg e he
    have hS:=hs e he
    unfold cloudBox; omega
  · obtain ⟨q,hq,heq⟩:=List.mem_flatMap.mp he
    have hb: q.1.x<cloudBox W H∧q.1.y<cloudBox W H:=by
      simp only [allPadPairs,List.mem_append] at hq
      rcases hq with ((hq|hq)|hq)|hq
      · obtain ⟨k,hk,rfl⟩:=List.mem_map.mp hq
        have h:=probe_box W H k (List.mem_range.mp hk)
        simp; omega
      all_goals
        obtain ⟨k,hk,rfl⟩:=List.mem_map.mp hq
        have h:=guard_box W H k (List.mem_range.mp hk)
        simp [cloudBox] at *; omega
    simp [expandPair] at heq
    rcases heq with rfl|rfl
    · exact ⟨hb.1,hb.2,by cases q.2.1 <;> simp [sign]⟩
    · exact ⟨hb.1,hb.2,by cases q.2.2 <;> simp [sign]⟩
theorem padOK_mem (W H:Nat) (p b u v:Nat→Pair) (h:padOK W H p b u v):
    ∀ q∈allPadPairs W H p b u v,q.2.1≠q.2.2:=by
  intro q hq
  simp only [allPadPairs,List.mem_append] at hq
  rcases hq with ((hq|hq)|hq)|hq
  · obtain ⟨k,hk,rfl⟩:=List.mem_map.mp hq; exact h.1 k (List.mem_range.mp hk)
  · obtain ⟨k,hk,rfl⟩:=List.mem_map.mp hq; exact h.2.1 k (List.mem_range.mp hk)
  · obtain ⟨k,hk,rfl⟩:=List.mem_map.mp hq; exact h.2.2.1 k (List.mem_range.mp hk)
  · obtain ⟨k,hk,rfl⟩:=List.mem_map.mp hq; exact h.2.2.2 k (List.mem_range.mp hk)
theorem expandAll_total_zero (l:List (Event×Pair)) (h:∀ q∈l,q.2.1≠q.2.2):total (expandAll l)=0:=by
  induction l with
  | nil=>rfl
  | cons q l ih=>
    change total (expandPair q.1 q.2++expandAll l)=0
    rw [total_append,ih (by intro a ha; exact h a (by simp [ha]))]
    have hh:pairWeight q.2=0:=(pair_zero_iff _).mpr (h q (by simp))
    simpa [expandPair,total,pairWeight] using hh
theorem literal_guarded_total (old:List Event) (W H:Nat) (p b u v:Nat→Pair) (h:padOK W H p b u v):
    total (literalGuardedCloud old W H p b u v)=total old:=by
  rw [literalGuardedCloud,total_append,expandAll_total_zero _ (padOK_mem _ _ _ _ _ _ h)]
  omega
#print axioms guarded_box_sign
#print axioms literal_guarded_total
end StrictGuard2

namespace StrictGuard2
def fillN (old:List Event) (W H:Nat):Nat:=old.length+14*probeN W H+6
def ffCloud (old:List Event) (W H:Nat) (p b u v:Nat→Pair) (a c d e:Bool) (s:Nat→Bool):List Event:=
  (literalGuardedCloud old W H p b u v++sdummy (cloudBox W H) a c d e)++
    filler (cloudBox W H+4) (fillN old W H) s
theorem dummy_upper (t:Int) (a b c d:Bool) (e:Event) (he:e∈sdummy t a b c d):e.x<t+4∧e.y<t+4:=by
  obtain ⟨f,hf,rfl⟩:=List.mem_map.mp he
  simp [dummy] at hf
  rcases hf with rfl|rfl|rfl|rfl <;> simp [shiftEvent] <;> omega
theorem final_sep (old:List Event) (W H:Nat) (p b u v:Nat→Pair) (a c d e:Bool) (s:Nat→Bool)
    (hg:gridBased old W H) (hs:∀ z∈old,z.w=1∨z.w= -1):
    ∀ z∈literalGuardedCloud old W H p b u v++sdummy (cloudBox W H) a c d e,
    ∀ g∈filler (cloudBox W H+4) (fillN old W H) s,z.x<g.x∧z.y<g.y:=by
  intro z hz g hg'
  obtain ⟨hx,hy,_⟩:=(filler_props _ _ _).2 g hg'
  rcases List.mem_append.mp hz with hz|hz
  · obtain ⟨hx',hy',_⟩:=guarded_box_sign old W H p b u v hg hs z hz; omega
  · obtain ⟨hx',hy'⟩:=dummy_upper _ _ _ _ _ z hz; omega
theorem ffCloud_good (old:List Event) (W H:Nat) (p b u v:Nat→Pair) (a c d e:Bool) (s:Nat→Bool)
    (hg:gridBased old W H) (hn:old.Nodup) (hpar:∀ x L,xs old x L%2=0)
    (hs:∀ z∈old,z.w=1∨z.w= -1) (heven:old.length%2=0):
    (total (ffCloud old W H p b u v a c d e s)=0∧groupScore (ffCloud old W H p b u v a c d e s)<3)↔
    (total old=0∧fullCap old∧padOK W H p b u v∧(dummyMask a c d e=5∨dummyMask a c d e=10)∧
      pairZero (filler (cloudBox W H+4) (fillN old W H) s)):=by
  let base:=literalGuardedCloud old W H p b u v
  let f:=filler (cloudBox W H+4) (fillN old W H) s
  have hf:=filler_props (cloudBox W H+4) (fillN old W H) s
  have hb:=guarded_box_sign old W H p b u v hg hs
  have hlen:base.length=old.length+14*probeN W H:=literal_guarded_len _ _ _ _ _ _ _
  have hE:base.length%2=0:=by rw [hlen]; omega
  have hFE:f.length%2=0:=by change (filler _ _ _).length%2=0; rw [hf.1]; unfold fillN; omega
  have hFL:base.length+4<f.length:=by change base.length+4<(filler _ _ _).length; rw [hlen,hf.1]; unfold fillN; omega
  change (total ((base++sdummy (cloudBox W H) a c d e)++f)=0∧groupScore ((base++sdummy (cloudBox W H) a c d e)++f)<3)↔_
  rw [padded_dummy_good base f _ _ _ _ _ (fun z hz=>(hb z hz).2.2) hE (fun z hz=>⟨(hb z hz).1,(hb z hz).2.1⟩)
      (final_sep old W H p b u v a c d e s hg hs) (filler_anti _ _ _) (fun z hz=>(hf.2 z hz).2.2) hFE hFL]
  have hc:anchorCap base↔fullCap old∧padOK W H p b u v:=literal_guarded_cap _ _ _ _ _ _ _ hg hn hpar
  rw [hc]
  constructor
  · rintro ⟨ht,⟨hc,hp⟩,hd,hf⟩
    rw [literal_guarded_total old W H p b u v hp] at ht
    exact ⟨ht,hc,hp,hd,hf⟩
  · rintro ⟨ht,hc,hp,hd,hf⟩
    exact ⟨by rw [literal_guarded_total old W H p b u v hp,ht],⟨hc,hp⟩,hd,hf⟩
theorem ffCloud_observed (old:List Event) (W H:Nat) (p b u v:Nat→Pair) (s:Nat→Bool)
    (hg:gridBased old W H) (hn:old.Nodup) (hpar:∀ x L,xs old x L%2=0)
    (hs:∀ z∈old,z.w=1∨z.w= -1) (heven:old.length%2=0)
    (ht:total old=0) (hc:fullCap old) (hp:padOK W H p b u v)
    (hf:pairZero (filler (cloudBox W H+4) (fillN old W H) s)):
    total (ffCloud old W H p b u v false false true true s)=0∧
      groupScore (ffCloud old W H p b u v false false true true s)=3:=by
  let base:=literalGuardedCloud old W H p b u v
  let f:=filler (cloudBox W H+4) (fillN old W H) s
  have hfp:=filler_props (cloudBox W H+4) (fillN old W H) s
  have hb:=guarded_box_sign old W H p b u v hg hs
  have hFE:f.length%2=0:=by change (filler _ _ _).length%2=0; rw [hfp.1]; unfold fillN; omega
  have hFL:0<f.length:=by change 0<(filler _ _ _).length; rw [hfp.1]; unfold fillN; omega
  exact padded_dummy_observed base f _ (by rw [literal_guarded_total _ _ _ _ _ _ _ hp,ht])
    ((literal_guarded_cap _ _ _ _ _ _ _ hg hn hpar).mpr ⟨hc,hp⟩) (fun z hz=>⟨(hb z hz).1,(hb z hz).2.1⟩)
    (final_sep old W H p b u v false false true true s hg hs) (filler_anti _ _ _) (fun z hz=>(hfp.2 z hz).2.2) hFE hFL hf
#print axioms ffCloud_good
#print axioms ffCloud_observed
end StrictGuard2

namespace GP2
open StrictGuard2
def apart (a b:List Event):Prop:=
  ((∀ e∈a,∀ f∈b,e.x<f.x)∨(∀ e∈a,∀ f∈b,f.x<e.x))∧
  ((∀ e∈a,∀ f∈b,e.y<f.y)∨(∀ e∈a,∀ f∈b,f.y<e.y))
def separatedPoints (outside block:List Event):Prop:=
  ∀ a∈outside, ((∀ e∈block,a.x<e.x)∨(∀ e∈block,e.x<a.x))∧
      ((∀ e∈block,a.y<e.y)∨(∀ e∈block,e.y<a.y))
theorem apart_symm (a b:List Event) (h:apart a b):apart b a:=by
  rcases h with ⟨hx,hy⟩
  constructor
  · rcases hx with hx|hx
    · exact Or.inr (fun f hf e he=>hx e he f hf)
    · exact Or.inl (fun f hf e he=>hx e he f hf)
  · rcases hy with hy|hy
    · exact Or.inr (fun f hf e he=>hy e he f hf)
    · exact Or.inl (fun f hf e he=>hy e he f hf)
theorem apart_separated (a b:List Event) (h:apart a b):separatedPoints a b:=by
  intro e he
  exact ⟨h.1.elim (fun hx=>Or.inl (hx e he)) (fun hx=>Or.inr (hx e he)),h.2.elim (fun hy=>Or.inl (hy e he)) (fun hy=>Or.inr (hy e he))⟩
theorem separated_quad_const (o b:List Event) (h:separatedPoints o b) (e f:Event) (he:e∈b) (hf:f∈b) (L B:Bool):
    quad o e.x e.y L B=quad o f.x f.y L B:=by
  unfold quad
  apply fs_congr
  intro a ha
  obtain ⟨hx,hy⟩:=h a ha
  have hX:side a.x e.x L=side a.x f.x L:=by
    rcases hx with hx|hx
    · have h1:=hx e he; have h2:=hx f hf
      have hn1:¬e.x<a.x:=by omega
      have hn2:¬f.x<a.x:=by omega
      cases L <;> simp [side,h1,h2,hn1,hn2]
    · have h1:=hx e he; have h2:=hx f hf
      have hn1:¬a.x<e.x:=by omega
      have hn2:¬a.x<f.x:=by omega
      cases L <;> simp [side,h1,h2,hn1,hn2]
  have hY:side a.y e.y B=side a.y f.y B:=by
    rcases hy with hy|hy
    · have h1:=hy e he; have h2:=hy f hf
      have hn1:¬e.y<a.y:=by omega
      have hn2:¬f.y<a.y:=by omega
      cases B <;> simp [side,h1,h2,hn1,hn2]
    · have h1:=hy e he; have h2:=hy f hf
      have hn1:¬a.y<e.y:=by omega
      have hn2:¬a.y<f.y:=by omega
      cases B <;> simp [side,h1,h2,hn1,hn2]
  rw [hX,hY]
theorem xs_extreme (b:List Event) (e:Event) (L B:Bool)
    (h:∀ f∈b,side f.x e.x L=false):quad b e.x e.y L B=0:=by
  unfold quad
  apply fs_eq_zero
  intro a ha; simp [h a ha]
theorem block_extreme_exists (b:List Event) (h:b≠[]) (L:Bool):∃ e∈b,∀ f∈b,side f.x e.x L=false:=by
  induction b with
  | nil=>contradiction
  | cons e b ih=>
    by_cases hb:b=[]
    · subst b
      refine ⟨e,by simp,?_⟩
      intro f hf
      have hEq:f=e:=by simpa using hf
      rw [hEq]
      cases L <;> simp [side]
    · obtain ⟨f,hf,hF⟩:=ih hb
      by_cases hE:side e.x f.x L=true
      · refine ⟨e,by simp,?_⟩
        intro a ha
        rcases List.mem_cons.mp ha with rfl|ha
        · cases L <;> simp [side]
        · have hh:=hF a ha
          cases L <;> simp [side] at hE hh ⊢ <;> omega
      · refine ⟨f,by simp [hf],?_⟩
        intro a ha
        have hfalse:side e.x f.x L=false:=by cases h:side e.x f.x L <;> simp_all
        rcases List.mem_cons.mp ha with ha|ha
        · rw [ha]; exact hfalse
        · exact hF a ha
theorem exterior_cap (o b:List Event) (h:separatedPoints o b) (hne:b≠[]) (hc:anchorCap (o++b)):
    ∀ e∈b,∀ L B,cap (quad o e.x e.y L B):=by
  intro e he L B
  obtain ⟨f,hf,hF⟩:=block_extreme_exists b hne L
  have hh:=hc f (List.mem_append.mpr (Or.inr hf)) L B
  rw [quad_append,xs_extreme b f L B hF] at hh
  rw [separated_quad_const o b h e f he hf L B]
  simpa using hh
theorem exterior_cap_split (pre b post:List Event) (h:separatedPoints (pre++post) b) (hne:b≠[]) (hc:anchorCap (pre++b++post)):
    ∀ e∈b,∀ L B,cap (quad (pre++post) e.x e.y L B):=by
  apply exterior_cap _ _ h hne
  intro e he L B
  have hmem:e∈pre++b++post:=by simp only [List.mem_append] at *; rcases he with (he|he)|he; exact Or.inl (Or.inl he); exact Or.inr he; exact Or.inl (Or.inr he)
  have hh:=hc e hmem L B
  simp only [quad_append] at *
  unfold cap at *; omega
theorem separated_quads_total (o b:List Event) (h:separatedPoints o b) (e:Event) (he:e∈b):
    quad o e.x e.y true true+quad o e.x e.y true false+quad o e.x e.y false true+quad o e.x e.y false false=total o:=by
  induction o with
  | nil=>rfl
  | cons a o ih=>
    have hh:=h a (by simp)
    have hT:separatedPoints o b:=by intro f hf; exact h f (by simp [hf])
    have hR:=ih hT
    simp [quad,side] at hR
    rcases hh.1 with hx|hx <;> rcases hh.2 with hy|hy
    all_goals
      have hX:=hx e he; have hY:=hy e he
      unfold quad at *
      simp only [fs_cons,total_cons] at *
      by_cases h1:a.x<e.x <;> by_cases h2:e.x<a.x <;> by_cases h3:a.y<e.y <;> by_cases h4:e.y<a.y <;> simp [side,h1,h2,h3,h4] <;> omega
theorem guard_zero (pre b post:List Event) (h:separatedPoints (pre++post) b) (hne:b≠[])
    (hc:anchorCap (pre++b++post)) (ht:total (pre++b++post)=0)
    (hp:∀ e∈b,∀ L B,quad (pre++post) e.x e.y L B%2=0):
    total b=0∧∀ e∈b,∀ L B,quad (pre++post) e.x e.y L B=0:=by
  have hZ:∀ e∈b,∀ L B,quad (pre++post) e.x e.y L B=0:=by
    intro e he L B
    exact even_cap _ (exterior_cap_split pre b post h hne hc e he L B) (hp e he L B)
  cases b with
  | nil=>contradiction
  | cons e l=>
    have hh:=separated_quads_total (pre++post) (e::l) h e (by simp)
    rw [hZ e (by simp) true true,hZ e (by simp) true false,hZ e (by simp) false true,hZ e (by simp) false false] at hh
    simp only [total_append] at *
    exact ⟨by omega,hZ⟩
#print axioms exterior_cap
#print axioms exterior_cap_split
#print axioms separated_quads_total
#print axioms guard_zero
end GP2

namespace GP2
open StrictGuard2
def probeY8 : List Nat := [1,3,5,7,2,4,0,6]
def probe8 (m:Nat):List Event:=(List.range 8).map (fun i:Nat=>⟨i,(probeY8[i]?).getD 0,sign (m.testBit i)⟩)
def checker (z:Int) (L B:Bool):Int:=if L==B then z else -z
def localCap (z:Int) (l:List Event):Prop:=∀ e∈l,∀ L B,cap (quad l e.x e.y L B+checker z L B)
def localCheck (z:Int) (l:List Event):Bool:=l.all (fun e=>sides.all (fun L=>sides.all (fun B=>decide (-1≤quad l e.x e.y L B+checker z L B∧quad l e.x e.y L B+checker z L B≤1))))
theorem localCheck_iff (z:Int) (l:List Event):localCheck z l=true↔localCap z l:=by
  unfold localCheck localCap cap
  simp only [List.all_eq_true,decide_eq_true_eq]
  constructor
  · intro h e he L B
    exact h e he L (by cases L <;> decide) B (by cases B <;> decide)
  · intro h e he L _ B _; exact h e he L B
def masksFor (z:Int):List Nat:=if z= -1 then [149,163] else if z=0 then [106,149] else if z=1 then [92,106] else []
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem probe8_lookup_neg : ∀ m:Fin 256, (total (probe8 m.val)=0∧localCheck (-1) (probe8 m.val)=true)↔m.val∈masksFor (-1):=by decide
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem probe8_lookup_zero : ∀ m:Fin 256, (total (probe8 m.val)=0∧localCheck 0 (probe8 m.val)=true)↔m.val∈masksFor 0:=by decide
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem probe8_lookup_pos : ∀ m:Fin 256, (total (probe8 m.val)=0∧localCheck 1 (probe8 m.val)=true)↔m.val∈masksFor 1:=by decide
theorem probe8_lookup (z:Int) (m:Nat) (hz:cap z) (hm:m<256):
    (total (probe8 m)=0∧localCap z (probe8 m))↔m∈masksFor z:=by
  have hh:z= -1∨z=0∨z=1:=by unfold cap at hz; omega
  rw [←localCheck_iff]
  rcases hh with rfl|rfl|rfl
  · exact probe8_lookup_neg ⟨m,hm⟩
  · exact probe8_lookup_zero ⟨m,hm⟩
  · exact probe8_lookup_pos ⟨m,hm⟩
theorem masksFor_count (z:Int) (hz:cap z):(masksFor z).length=2:=by
  have hh:z= -1∨z=0∨z=1:=by unfold cap at hz; omega
  rcases hh with rfl|rfl|rfl <;> decide
theorem probe8_props (m:Nat):(probe8 m).length=8∧
    ∀ e∈probe8 m,0≤e.x∧e.x<8∧0≤e.y∧e.y<8∧(e.w=1∨e.w= -1):=by
  constructor
  · simp [probe8]
  · intro e he
    obtain ⟨i,hi,rfl⟩:=List.mem_map.mp he
    have hh:i<8:=List.mem_range.mp hi
    have hy:(probeY8[i]?).getD 0<8:=by
      have hi':i<probeY8.length:=by simpa [probeY8] using hh
      rw [List.getElem?_eq_getElem hi']
      simp only [Option.getD_some]
      have hh':probeY8[i]∈probeY8:=List.mem_iff_getElem.mpr ⟨i,hi',rfl⟩
      have hAll:∀ y∈probeY8,y<8:=by intro y hy; simp [probeY8] at hy; omega
      exact hAll _ hh'
    have hs:sign (m.testBit i)=1∨sign (m.testBit i)= -1:=by cases m.testBit i <;> decide
    change 0≤(i:Int)∧(i:Int)<8∧0≤((probeY8[i]?).getD 0:Int)∧((probeY8[i]?).getD 0:Int)<8∧_
    exact ⟨by omega,by omega,by omega,by omega,hs⟩
#print axioms probe8_lookup
#print axioms masksFor_count
end GP2

namespace GP2
open StrictGuard2
theorem quad_apart_uniform (a b:List Event) (h:apart a b) (e:Event) (he:e∈b) (L B:Bool):
    quad a e.x e.y L B=0∨quad a e.x e.y L B=total a:=by
  cases a with
  | nil=>exact Or.inl rfl
  | cons f l=>
    let pred:=fun z:Event=>side z.x e.x L&&side z.y e.y B
    have hU:∀ z∈f::l,pred z=pred f:=by
      intro z hz
      have hf:f∈f::l:=by simp
      have hx:side z.x e.x L=side f.x e.x L:=by
        rcases h.1 with hh|hh
        · have h1:=hh z hz e he; have h2:=hh f hf e he
          have hn1:¬e.x<z.x:=by omega
          have hn2:¬e.x<f.x:=by omega
          cases L <;> simp [side,h1,h2,hn1,hn2]
        · have h1:=hh z hz e he; have h2:=hh f hf e he
          have hn1:¬z.x<e.x:=by omega
          have hn2:¬f.x<e.x:=by omega
          cases L <;> simp [side,h1,h2,hn1,hn2]
      have hy:side z.y e.y B=side f.y e.y B:=by
        rcases h.2 with hh|hh
        · have h1:=hh z hz e he; have h2:=hh f hf e he
          have hn1:¬e.y<z.y:=by omega
          have hn2:¬e.y<f.y:=by omega
          cases B <;> simp [side,h1,h2,hn1,hn2]
        · have h1:=hh z hz e he; have h2:=hh f hf e he
          have hn1:¬z.y<e.y:=by omega
          have hn2:¬f.y<e.y:=by omega
          cases B <;> simp [side,h1,h2,hn1,hn2]
      change (side z.x e.x L&&side z.y e.y B)=(side f.x e.x L&&side f.y e.y B)
      rw [hx,hy]
    change fs (f::l) pred=0∨fs (f::l) pred=total (f::l)
    cases hp:pred f
    · exact Or.inl (fs_eq_zero _ _ (by intro z hz; rw [hU z hz,hp]))
    · exact Or.inr (fs_all _ _ (by intro z hz; rw [hU z hz,hp]))
theorem quad_apart_even (a b:List Event) (h:apart a b) (e:Event) (he:e∈b) (L B:Bool) (ht:total a%2=0):
    quad a e.x e.y L B%2=0:=by rcases quad_apart_uniform a b h e he L B with hh|hh <;> rw [hh] <;> omega
theorem quad_apart_zero (a b:List Event) (h:apart a b) (e:Event) (he:e∈b) (L B:Bool) (ht:total a=0):
    quad a e.x e.y L B=0:=by rcases quad_apart_uniform a b h e he L B with hh|hh <;> omega
theorem separated_flatten (parts:List (List Event)) (b:List Event)
    (h:∀ a∈parts,apart a b):separatedPoints parts.flatten b:=by
  intro e he
  obtain ⟨a,ha,he⟩:=List.mem_flatten.mp he
  exact apart_separated a b (h a ha) e he
theorem flat_quad_even (parts:List (List Event)) (b:List Event) (e:Event) (he:e∈b) (L B:Bool)
    (hA:∀ a∈parts,apart a b) (hT:∀ a∈parts,total a%2=0):
    quad parts.flatten e.x e.y L B%2=0:=by
  induction parts with
  | nil=>rfl
  | cons a p ih=>
    change quad (a++p.flatten) e.x e.y L B%2=0
    rw [quad_append]
    have hh:=quad_apart_even a b (hA a (by simp)) e he L B (hT a (by simp))
    have hr:=ih (fun a ha=>hA a (by simp [ha])) (fun a ha=>hT a (by simp [ha]))
    omega
theorem flat_quad_zero (parts:List (List Event)) (b:List Event) (e:Event) (he:e∈b) (L B:Bool)
    (hA:∀ a∈parts,apart a b) (hT:∀ a∈parts,total a=0):
    quad parts.flatten e.x e.y L B=0:=by
  induction parts with
  | nil=>rfl
  | cons a p ih=>
    change quad (a++p.flatten) e.x e.y L B=0
    rw [quad_append,quad_apart_zero a b (hA a (by simp)) e he L B (hT a (by simp)),
      ih (fun a ha=>hA a (by simp [ha])) (fun a ha=>hT a (by simp [ha]))]
    decide
theorem separated_append (a b g:List Event) (ha:separatedPoints a g) (hb:separatedPoints b g):separatedPoints (a++b) g:=by
  intro e he; rcases List.mem_append.mp he with h|h; exact ha e h; exact hb e h
theorem old_guard_quad_even (old b:List Event) (h:∀ e∈b,∀ f∈old,e.y<f.y)
    (hp:∀ e∈b,∀ L,xs old e.x L%2=0):
    ∀ e∈b,∀ L B,quad old e.x e.y L B%2=0:=by
  intro e he L B
  have hh:=quad_above old e.x e.y L (h e he)
  cases B
  · rw [hh.1]; exact hp e he L
  · rw [hh.2]; decide
#print axioms quad_apart_uniform
#print axioms flat_quad_even
#print axioms flat_quad_zero
end GP2

namespace GP2
open StrictGuard2
theorem apart_context (pre post:List (List Event)) (b:List Event) (hp:(pre++b::post).Pairwise apart):
    (∀ a∈pre,apart a b)∧(∀ a∈post,apart a b):=by
  obtain ⟨_,hP,hCross⟩:=List.pairwise_append.mp hp
  constructor
  · intro a ha; exact hCross a ha b (by simp)
  · intro a ha; exact apart_symm b a ((List.pairwise_cons.mp hP).1 a ha)
theorem xs_apart_const (a b:List Event) (h:apart a b) (e:Event) (he:e∈b) (L:Bool):
    xs a e.x L=0∨xs a e.x L=total a:=by
  unfold xs
  rcases h.1 with h|h
  · cases L
    · exact Or.inl (fs_eq_zero _ _ (by intro f hf; have hh:=h f hf e he; simp [side,show ¬e.x<f.x by omega]))
    · exact Or.inr (fs_all _ _ (by intro f hf; simp [side,h f hf e he]))
  · cases L
    · exact Or.inr (fs_all _ _ (by intro f hf; simp [side,h f hf e he]))
    · exact Or.inl (fs_eq_zero _ _ (by intro f hf; have hh:=h f hf e he; simp [side,show ¬f.x<e.x by omega]))
theorem outside_xsum (o b:List Event) (h:separatedPoints o b) (e:Event) (he:e∈b):
    ∀ L,xs o e.x L=quad o e.x e.y L true+quad o e.x e.y L false:=by
  intro L
  induction o with
  | nil=>rfl
  | cons a o ih=>
    have hY:=(h a (by simp)).2
    have hR:=ih (by intro f hf; exact h f (by simp [hf]))
    unfold xs quad at *
    simp only [fs_cons]
    rcases hY with hY|hY
    · have hh:=hY e he
      have hh':¬e.y<a.y:=by omega
      have h1:side a.y e.y true=true:=by simp [side,hh]
      have h2:side a.y e.y false=false:=by simp [side,hh']
      rw [h1,h2]
      cases hX:side a.x e.x L <;> simp <;> omega
    · have hh:=hY e he
      have hh':¬a.y<e.y:=by omega
      have h1:side a.y e.y true=false:=by simp [side,hh']
      have h2:side a.y e.y false=true:=by simp [side,hh]
      rw [h1,h2]
      cases hX:side a.x e.x L <;> simp <;> omega
theorem guard_zero_in_parts (old:List Event) (parts:List (List Event)) (g:List Event)
    (hg:g∈parts) (hne:g≠[]) (hpa:parts.Pairwise apart)
    (hOld:separatedPoints old g)
    (hBelow:∀ e∈g,∀ f∈old,e.y<f.y) (hp:∀ e∈g,∀ L,xs old e.x L%2=0)
    (hEven:∀ a∈parts,total a%2=0)
    (hc:anchorCap (old++parts.flatten)) (ht:total (old++parts.flatten)=0):
    total g=0∧∀ L,∃ e∈g,xs (old++parts.flatten) e.x L=0:=by
  obtain ⟨pre,post,hs⟩:=List.mem_iff_append.mp hg
  subst parts
  obtain ⟨hPre,hPost⟩:=apart_context pre post g hpa
  have hSep:separatedPoints ((old++pre.flatten)++post.flatten) g:=
    separated_append _ _ _ (separated_append _ _ _ hOld (separated_flatten pre g hPre)) (separated_flatten post g hPost)
  have hcap:anchorCap (old++pre.flatten++g++post.flatten):=by
    simpa [List.flatten_append,List.flatten_cons,List.append_assoc] using hc
  have htotal:total (old++pre.flatten++g++post.flatten)=0:=by
    simpa [List.flatten_append,List.flatten_cons,List.append_assoc] using ht
  have heven:∀ e∈g,∀ L B,quad ((old++pre.flatten)++post.flatten) e.x e.y L B%2=0:=by
    intro e he L B
    simp only [quad_append]
    have hO:=old_guard_quad_even old g hBelow hp e he L B
    have hP:=flat_quad_even pre g e he L B hPre (by intro a ha; exact hEven a (by simp [ha]))
    have hQ:=flat_quad_even post g e he L B hPost (by intro a ha; exact hEven a (by simp [ha]))
    omega
  have hh:=guard_zero (old++pre.flatten) g post.flatten hSep hne hcap htotal heven
  refine ⟨hh.1,?_⟩
  intro L
  obtain ⟨e,he,hE⟩:=block_extreme_exists g hne L
  refine ⟨e,he,?_⟩
  have hX:=outside_xsum ((old++pre.flatten)++post.flatten) g hSep e he L
  rw [hh.2 e he L true,hh.2 e he L false] at hX
  have hG:xs g e.x L=0:=fs_eq_zero _ _ hE
  simp only [List.flatten_append,List.flatten_cons,xs_append] at *
  omega
#print axioms guard_zero_in_parts
#print axioms outside_xsum
end GP2

namespace GP2
open StrictGuard2
theorem prefix_interval (l:List Event) (a b:Int) (hab:a≤b):
    xs l b true-xs l a true=fs l (fun e=>decide (a≤e.x∧e.x<b)):=by
  induction l with
  | nil=>rfl
  | cons e l ih=>
    rw [xs_cons,xs_cons,fs_cons]
    simp at ih
    by_cases h1:e.x<a
    · have h2:e.x<b:=by omega
      have hn:¬a≤e.x:=by omega
      simp [side,h1,h2,hn]; omega
    · by_cases h2:e.x<b
      · have hh:a≤e.x:=by omega
        simp [side,h1,h2,hh]; omega
      · simp [side,h1,h2]; omega
theorem bracket_zero (pre probe post:List Event) (a b:Int) (hab:a≤b)
    (hP:∀ e∈probe,a≤e.x∧e.x<b) (hO:∀ e∈pre++post,¬(a≤e.x∧e.x<b))
    (ha:xs (pre++probe++post) a true=0) (hb:xs (pre++probe++post) b true=0):total probe=0:=by
  have h:=prefix_interval (pre++probe++post) a b hab
  rw [ha,hb,fs_append,fs_append,fs_all probe _ (by intro e he; simp [hP e he]),
    fs_eq_zero pre _ (by intro e he; simp [hO e (List.mem_append.mpr (Or.inl he))]),
    fs_eq_zero post _ (by intro e he; simp [hO e (List.mem_append.mpr (Or.inr he))])] at h
  omega
#print axioms bracket_zero
end GP2

namespace GP2
open StrictGuard2
theorem guard_extreme_in_parts (old:List Event) (parts:List (List Event)) (g:List Event)
    (hg:g∈parts) (hne:g≠[]) (hpa:parts.Pairwise apart)
    (hOld:separatedPoints old g)
    (hBelow:∀ e∈g,∀ f∈old,e.y<f.y) (hp:∀ e∈g,∀ L,xs old e.x L%2=0)
    (hEven:∀ a∈parts,total a%2=0)
    (hc:anchorCap (old++parts.flatten)) (ht:total (old++parts.flatten)=0):
    total g=0∧∀ L,∃ e∈g,(∀ f∈g,side f.x e.x L=false)∧xs (old++parts.flatten) e.x L=0:=by
  obtain ⟨pre,post,hs⟩:=List.mem_iff_append.mp hg
  subst parts
  obtain ⟨hPre,hPost⟩:=apart_context pre post g hpa
  have hSep:separatedPoints ((old++pre.flatten)++post.flatten) g:=
    separated_append _ _ _ (separated_append _ _ _ hOld (separated_flatten pre g hPre)) (separated_flatten post g hPost)
  have hcap:anchorCap (old++pre.flatten++g++post.flatten):=by
    simpa [List.flatten_append,List.flatten_cons,List.append_assoc] using hc
  have htotal:total (old++pre.flatten++g++post.flatten)=0:=by
    simpa [List.flatten_append,List.flatten_cons,List.append_assoc] using ht
  have heven:∀ e∈g,∀ L B,quad ((old++pre.flatten)++post.flatten) e.x e.y L B%2=0:=by
    intro e he L B
    simp only [quad_append]
    have hO:=old_guard_quad_even old g hBelow hp e he L B
    have hP:=flat_quad_even pre g e he L B hPre (by intro a ha; exact hEven a (by simp [ha]))
    have hQ:=flat_quad_even post g e he L B hPost (by intro a ha; exact hEven a (by simp [ha]))
    omega
  have hh:=guard_zero (old++pre.flatten) g post.flatten hSep hne hcap htotal heven
  refine ⟨hh.1,?_⟩
  intro L
  obtain ⟨e,he,hE⟩:=block_extreme_exists g hne L
  refine ⟨e,he,hE,?_⟩
  have hX:=outside_xsum ((old++pre.flatten)++post.flatten) g hSep e he L
  rw [hh.2 e he L true,hh.2 e he L false] at hX
  have hG:xs g e.x L=0:=fs_eq_zero _ _ hE
  simp only [List.flatten_append,List.flatten_cons,xs_append] at *
  omega

def xBefore (a b:List Event):Prop:=∀ e∈a,∀ f∈b,e.x<f.x
theorem before_trans (a b c:List Event) (hb:b≠[]) (hab:xBefore a b) (hbc:xBefore b c):xBefore a c:=by
  intro e he f hf
  cases b with
  | nil=>contradiction
  | cons g b=>have h1:=hab e he g (by simp); have h2:=hbc g (by simp) f hf; omega
theorem left_min_bound (g:List Event) (e:Event) (h:∀ f∈g,side f.x e.x true=false):
    ∀ f∈g,e.x≤f.x:=by intro f hf; have hh:=h f hf; simp [side] at hh; omega
theorem probe_bracket_triplet (pre left probe right post old:List Event) (a b:Event)
    (ha:a∈left) (hb:b∈right)
    (hminA:∀ e∈left,a.x≤e.x) (hminB:∀ e∈right,b.x≤e.x)
    (hl:xBefore left probe) (hr:xBefore probe right) (hlr:xBefore left right)
    (hpre:∀ e∈pre,e.x<a.x) (hpost:∀ e∈post,b.x≤e.x)
    (hOld:∀ e∈old,e.x<a.x∨b.x≤e.x)
    (hleft:total left=0)
    (hX:xs (old++pre++left++probe++right++post) a.x true=0)
    (hY:xs (old++pre++left++probe++right++post) b.x true=0):
    total probe=0:=by
  have hab:a.x≤b.x:=by have h:=hlr a ha b hb; omega
  have h:=prefix_interval (old++pre++left++probe++right++post) a.x b.x hab
  rw [hX,hY] at h
  simp only [fs_append] at h
  have hO:fs old (fun e=>decide (a.x≤e.x∧e.x<b.x))=0:=fs_eq_zero _ _ (by
    intro e he; have ho:=hOld e he; simp; omega)
  have hA:fs pre (fun e=>decide (a.x≤e.x∧e.x<b.x))=0:=fs_eq_zero _ _ (by
    intro e he; have hh:=hpre e he; simp; omega)
  have hB:fs post (fun e=>decide (a.x≤e.x∧e.x<b.x))=0:=fs_eq_zero _ _ (by
    intro e he; have hh:=hpost e he; simp; omega)
  have hL:fs left (fun e=>decide (a.x≤e.x∧e.x<b.x))=total left:=fs_all _ _ (by
    intro e he; have h1:=hminA e he; have h2:=hlr e he b hb; simp [h1,h2])
  have hR:fs right (fun e=>decide (a.x≤e.x∧e.x<b.x))=0:=fs_eq_zero _ _ (by
    intro e he; have hh:=hminB e he; simp; omega)
  have hP:fs probe (fun e=>decide (a.x≤e.x∧e.x<b.x))=total probe:=fs_all _ _ (by
    intro e he; have h1:=hl a ha e he; have h2:=hr e he b hb; simp [show a.x≤e.x by omega,h2])
  rw [hO,hA,hB,hL,hR,hP,hleft] at h
  omega
#print axioms guard_extreme_in_parts
#print axioms probe_bracket_triplet
end GP2

namespace GP2
open StrictGuard2
structure Cell where
  i:Nat
  j:Nat
  w:Int
  deriving DecidableEq,Repr
def stride (W H:Nat):Nat:=40*(W+H+2)
def oldPX (W H i j:Nat):Nat:=stride W H*(i+1)+j
def oldPY (W H i j:Nat):Nat:=stride W H*(j+1)+(W-i)
def px (W H i j:Nat):Nat:=stride W H*i+(W+H+20)+30*(j+1)
def py (W H i j:Nat):Nat:=stride W H*j+(W+H+20)+30*(i+1)
def jitter (W H:Nat) (a:Cell):Event:=⟨oldPX W H a.i a.j,oldPY W H a.i a.j,a.w⟩
def raw (a:Cell):Event:=⟨a.i,a.j,a.w⟩
theorem stride_bounds (W H:Nat):H<stride W H∧W<stride W H∧30*(H+1)+12<stride W H∧30*(W+1)+8<stride W H:=by unfold stride; omega
theorem oldPX_lt (W H i j r s:Nat) (hj:j<H) (hs:s<H):
    oldPX W H i j<oldPX W H r s↔i<r∨(i=r∧j<s):=by
  have hm:0<stride W H:=by unfold stride; omega
  have hb: j<stride W H∧s<stride W H:=by have h:=stride_bounds W H; omega
  by_cases he:i=r
  · subst r; simp [oldPX]
  · by_cases h:i<r
    · have h1:=Nat.mul_le_mul_left (stride W H) (show i+2≤r+1 by omega)
      rw [show i+2=(i+1)+1 by omega,Nat.mul_add,Nat.mul_one] at h1
      unfold oldPX; omega
    · have h1:=Nat.mul_le_mul_left (stride W H) (show r+2≤i+1 by omega)
      rw [show r+2=(r+1)+1 by omega,Nat.mul_add,Nat.mul_one] at h1
      unfold oldPX; omega
theorem oldPY_lt (W H i j r s:Nat) (hi:i<W) (hr:r<W):
    oldPY W H i j<oldPY W H r s↔j<s∨(j=s∧r<i):=by
  have hm:=stride_bounds W H
  by_cases he:j=s
  · subst s; simp [oldPY]; omega
  · by_cases h:j<s
    · have h1:=Nat.mul_le_mul_left (stride W H) (show j+2≤s+1 by omega)
      rw [show j+2=(j+1)+1 by omega,Nat.mul_add,Nat.mul_one] at h1
      unfold oldPY; omega
    · have h1:=Nat.mul_le_mul_left (stride W H) (show s+2≤j+1 by omega)
      rw [show s+2=(s+1)+1 by omega,Nat.mul_add,Nat.mul_one] at h1
      unfold oldPY; omega
theorem jitter_axes (W H:Nat) (a b:Cell) (ha:a.i<W∧a.j<H) (hb:b.i<W∧b.j<H) (h:a.i≠b.i∨a.j≠b.j):
    (jitter W H a).x≠(jitter W H b).x∧(jitter W H a).y≠(jitter W H b).y:=by
  have h1:=oldPX_lt W H a.i a.j b.i b.j ha.2 hb.2
  have h2:=oldPX_lt W H b.i b.j a.i a.j hb.2 ha.2
  have h3:=oldPY_lt W H a.i a.j b.i b.j ha.1 hb.1
  have h4:=oldPY_lt W H b.i b.j a.i a.j hb.1 ha.1
  change (oldPX W H a.i a.j:Int)≠oldPX W H b.i b.j∧(oldPY W H a.i a.j:Int)≠oldPY W H b.i b.j
  omega
theorem jitter_quadrant (W H:Nat) (a e:Cell) (ha:a.i<W∧a.j<H) (he:e.i<W∧e.j<H) (L B:Bool):
    (side (jitter W H a).x (jitter W H e).x L&&side (jitter W H a).y (jitter W H e).y B)=
    ((decide (a.i<e.i+(if B then 1 else 0))==L)&&
      (decide (a.j<e.j+(if L then 0 else 1))==B)):=by
  have h1:(oldPX W H a.i a.j:Int)<oldPX W H e.i e.j↔a.i<e.i∨(a.i=e.i∧a.j<e.j):=by exact_mod_cast oldPX_lt W H a.i a.j e.i e.j ha.2 he.2
  have h2:(oldPX W H e.i e.j:Int)<oldPX W H a.i a.j↔e.i<a.i∨(e.i=a.i∧e.j<a.j):=by exact_mod_cast oldPX_lt W H e.i e.j a.i a.j he.2 ha.2
  have h3:(oldPY W H a.i a.j:Int)<oldPY W H e.i e.j↔a.j<e.j∨(a.j=e.j∧e.i<a.i):=by exact_mod_cast oldPY_lt W H a.i a.j e.i e.j ha.1 he.1
  have h4:(oldPY W H e.i e.j:Int)<oldPY W H a.i a.j↔e.j<a.j∨(e.j=a.j∧a.i<e.i):=by exact_mod_cast oldPY_lt W H e.i e.j a.i a.j he.1 ha.1
  rw [Bool.eq_iff_iff]
  cases L <;> cases B <;> simp [jitter,side,h1,h2,h3,h4] <;> omega
#print axioms jitter_axes
#print axioms jitter_quadrant
end GP2

namespace GP2
open StrictGuard2
theorem cutX_gap (W H i j r s t:Nat) (_hj:j≤H) (_hs:s<H) (_ht:t≤11):
    (r<i→oldPX W H r s<px W H i j+t)∧(i≤r→px W H i j+t<oldPX W H r s):=by
  have hm:W+H+20+30*(H+1)+12<stride W H:=by unfold stride; omega
  constructor
  · intro hr
    have hh:=Nat.mul_le_mul_left (stride W H) (show r+1≤i by omega)
    unfold oldPX px; omega
  · intro hr
    have hh:=Nat.mul_le_mul_left (stride W H) (show i+1≤r+1 by omega)
    rw [Nat.mul_add,Nat.mul_one] at hh
    unfold oldPX px; omega
theorem cutY_gap (W H i j r s t:Nat) (_hi:i≤W) (_hr:r<W) (_ht:t≤7):
    (s<j→oldPY W H r s<py W H i j+t)∧(j≤s→py W H i j+t<oldPY W H r s):=by
  have hm:W+H+20+30*(W+1)+8<stride W H:=by unfold stride; omega
  constructor
  · intro hs
    have hh:=Nat.mul_le_mul_left (stride W H) (show s+1≤j by omega)
    unfold oldPY py; omega
  · intro hs
    have hh:=Nat.mul_le_mul_left (stride W H) (show j+1≤s+1 by omega)
    rw [Nat.mul_add,Nat.mul_one] at hh
    unfold oldPY py; omega
theorem px_order (W H i j r s:Nat) (_hj:j≤H) (_hs:s≤H) (h:i<r∨(i=r∧j<s)):
    px W H i j+11<px W H r s:=by
  have hm:W+H+20+30*(H+1)+12<stride W H:=by unfold stride; omega
  rcases h with h|⟨rfl,h⟩
  · have hh:=Nat.mul_le_mul_left (stride W H) (show i+1≤r by omega)
    rw [Nat.mul_add,Nat.mul_one] at hh
    unfold px; omega
  · unfold px; omega
theorem py_order (W H i j r s:Nat) (_hi:i≤W) (_hr:r≤W) (h:j<s∨(j=s∧i<r)):
    py W H i j+7<py W H r s:=by
  have hm:W+H+20+30*(W+1)+8<stride W H:=by unfold stride; omega
  rcases h with h|⟨rfl,h⟩
  · have hh:=Nat.mul_le_mul_left (stride W H) (show j+1≤s by omega)
    rw [Nat.mul_add,Nat.mul_one] at hh
    unfold py; omega
  · unfold py; omega
#print axioms cutX_gap
#print axioms cutY_gap
#print axioms px_order
#print axioms py_order
end GP2

namespace GP2
open StrictGuard2
def cutPX (W H k:Nat):Nat:=px W H (k/(H+1)) (k%(H+1))
def cutPY (W H k:Nat):Nat:=py W H (k/(H+1)) (k%(H+1))
def guardY (W H k:Nat):Int:=4*(k:Int)-4*(probeN W H:Int)
def translate (l:List Event) (x y:Int):List Event:=l.map (fun e=>⟨e.x+x,e.y+y,e.w⟩)
def gpProbe (W H k m:Nat):List Event:=translate (probe8 m) (cutPX W H k+2) (cutPY W H k)
def gpGuard (W H k:Nat) (right:Bool) (p:Pair):List Event:=
  let x:Int:=cutPX W H k+(if right then 10 else 0)
  let y:Int:=guardY W H k+(if right then 2 else 0)
  [⟨x,y,sign p.1⟩,⟨x+1,y+1,sign p.2⟩]
theorem gpProbe_props (W H k m:Nat):(gpProbe W H k m).length=8∧
    ∀ e∈gpProbe W H k m,(cutPX W H k:Int)+2≤e.x∧e.x≤(cutPX W H k:Int)+9∧
    (cutPY W H k:Int)≤e.y∧e.y≤(cutPY W H k:Int)+7∧(e.w=1∨e.w= -1):=by
  have hp:=probe8_props m
  constructor
  · simp [gpProbe,translate,hp.1]
  · intro e he
    obtain ⟨f,hf,rfl⟩:=List.mem_map.mp he
    obtain ⟨h1,h2,h3,h4,hs⟩:=hp.2 f hf
    change (cutPX W H k:Int)+2≤f.x+((cutPX W H k:Int)+2)∧f.x+((cutPX W H k:Int)+2)≤(cutPX W H k:Int)+9∧
      (cutPY W H k:Int)≤f.y+cutPY W H k∧f.y+cutPY W H k≤(cutPY W H k:Int)+7∧_
    exact ⟨by omega,by omega,by omega,by omega,hs⟩
theorem gpGuard_props (W H k:Nat) (right:Bool) (p:Pair):
    (gpGuard W H k right p).length=2∧∀ e∈gpGuard W H k right p,
      (cutPX W H k:Int)+(if right then 10 else 0)≤e.x∧e.x≤(cutPX W H k:Int)+(if right then 11 else 1)∧
      guardY W H k+(if right then 2 else 0)≤e.y∧e.y≤guardY W H k+(if right then 3 else 1)∧(e.w=1∨e.w= -1):=by
  constructor
  · simp [gpGuard]
  · intro e he
    simp [gpGuard] at he
    rcases he with rfl|rfl <;> cases right <;> simp <;> first | cases p.1 <;> simp [sign] <;> omega | cases p.2 <;> simp [sign] <;> omega
theorem gpGuard_total (W H k:Nat) (right:Bool) (p:Pair):total (gpGuard W H k right p)=pairWeight p:=by simp [gpGuard,total,pairWeight]
theorem translate_total (l:List Event) (x y:Int):total (translate l x y)=total l:=by simp [total,translate,List.map_map,Function.comp_def]
theorem translate_quad (l:List Event) (x y a b:Int) (L B:Bool):
    quad (translate l x y) (a+x) (b+y) L B=quad l a b L B:=by
  induction l with
  | nil=>rfl
  | cons e l ih=>
    change fs (⟨e.x+x,e.y+y,e.w⟩::translate l x y) _=fs (e::l) _
    rw [fs_cons,fs_cons]
    have hx:side (e.x+x) (a+x) L=side e.x a L:=by cases L <;> simp [side]
    have hy:side (e.y+y) (b+y) B=side e.y b B:=by cases B <;> simp [side]
    change (if side (e.x+x) (a+x) L&&side (e.y+y) (b+y) B then e.w else 0)+quad (translate l x y) (a+x) (b+y) L B=_
    rw [hx,hy,ih]; rfl
theorem translate_localCap (z:Int) (l:List Event) (x y:Int):localCap z (translate l x y)↔localCap z l:=by
  constructor
  · intro h e he L B
    have hh:=h ⟨e.x+x,e.y+y,e.w⟩ (List.mem_map.mpr ⟨e,he,rfl⟩) L B
    change cap (quad (translate l x y) (e.x+x) (e.y+y) L B+checker z L B) at hh
    rwa [translate_quad] at hh
  · intro h e he L B
    obtain ⟨f,hf,rfl⟩:=List.mem_map.mp he
    change cap (quad (translate l x y) (f.x+x) (f.y+y) L B+checker z L B)
    rw [translate_quad]; exact h f hf L B
theorem gpProbe_lookup (W H k m:Nat) (z:Int) (hz:cap z) (hm:m<256):
    total (gpProbe W H k m)=0∧localCap z (gpProbe W H k m)↔m∈masksFor z:=by
  rw [gpProbe,translate_total,translate_localCap,probe8_lookup z m hz hm]
#print axioms gpProbe_props
#print axioms gpGuard_props
#print axioms gpProbe_lookup
end GP2

namespace GP2
open StrictGuard2
def blockAt (W H:Nat) (p q:Nat→Pair) (m:Nat→Nat) (t:Nat):List Event:=
  if t%3=0 then gpGuard W H (t/3) false (p (t/3))
  else if t%3=1 then gpProbe W H (t/3) (m (t/3))
  else gpGuard W H (t/3) true (q (t/3))
def roster (W H:Nat) (p q:Nat→Pair) (m:Nat→Nat):List (List Event):=
  (List.range (3*probeN W H)).map (blockAt W H p q m)
def lowOff (t:Nat):Nat:=if t%3=0 then 0 else if t%3=1 then 2 else 10
def highOff (t:Nat):Nat:=if t%3=0 then 1 else if t%3=1 then 9 else 11
theorem offset_bounds (t:Nat):lowOff t≤highOff t∧highOff t≤11:=by
  have h:t%3=0∨t%3=1∨t%3=2:=by omega
  rcases h with h|h|h <;> simp [lowOff,highOff,h]
theorem blockAt_x (W H:Nat) (p q:Nat→Pair) (m:Nat→Nat) (t:Nat):
    ∀ e∈blockAt W H p q m t,(cutPX W H (t/3):Int)+lowOff t≤e.x∧e.x≤(cutPX W H (t/3):Int)+highOff t:=by
  intro e he
  by_cases h:t%3=0
  · simp [blockAt,h] at he
    have hh:=(gpGuard_props W H (t/3) false (p (t/3))).2 e he
    simp [lowOff,highOff,h] at *
    exact ⟨hh.1,hh.2.1⟩
  · by_cases h':t%3=1
    · simp [blockAt,h'] at he
      have hh:=(gpProbe_props W H (t/3) (m (t/3))).2 e he
      simp [lowOff,highOff,h']
      exact ⟨hh.1,hh.2.1⟩
    · simp [blockAt,h,h'] at he
      have hh:=(gpGuard_props W H (t/3) true (q (t/3))).2 e he
      simp [lowOff,highOff,h,h'] 
      exact ⟨hh.1,hh.2.1⟩
theorem cutPX_order (W H k l:Nat) (hk:k<probeN W H) (hl:l<probeN W H) (h:k<l):
    cutPX W H k+11<cutPX W H l:=by
  obtain ⟨he,hi,hj⟩:=probe_decode W H k hk
  obtain ⟨he',hi',hj'⟩:=probe_decode W H l hl
  unfold cutPX
  apply px_order W H _ _ _ _ hj hj'
  have hh: k/(H+1)≤l/(H+1):=Nat.div_le_div_right (Nat.le_of_lt h)
  by_cases heq:k/(H+1)=l/(H+1)
  · right; refine ⟨heq,?_⟩; rw [heq] at he; omega
  · exact Or.inl (by omega)
theorem blockAt_x_order (W H:Nat) (p q:Nat→Pair) (m:Nat→Nat) (t u:Nat) (ht:t<3*probeN W H) (hu:u<3*probeN W H) (h:t<u):
    xBefore (blockAt W H p q m t) (blockAt W H p q m u):=by
  intro e he f hf
  obtain ⟨_,hx⟩:=blockAt_x W H p q m t e he
  obtain ⟨hy,_⟩:=blockAt_x W H p q m u f hf
  have h1:=offset_bounds t
  have h2:=offset_bounds u
  have hh:t/3≤u/3:=Nat.div_le_div_right (Nat.le_of_lt h)
  by_cases htu:t/3=u/3
  · have hM:t%3<u%3:=by omega
    have hOff:highOff t<lowOff u:=by
      have hT:t%3=0∨t%3=1∨t%3=2:=by omega
      have hU:u%3=0∨u%3=1∨u%3=2:=by omega
      rcases hT with hT|hT|hT <;> rcases hU with hU|hU|hU <;> simp [highOff,lowOff,hT,hU] <;> omega
    rw [htu] at hx
    omega
  · have hp:=cutPX_order W H (t/3) (u/3) (by omega) (by omega) (by omega)
    omega
theorem blockAt_len_even (W H:Nat) (p q:Nat→Pair) (m:Nat→Nat) (t:Nat):
    (blockAt W H p q m t).length%2=0∧(blockAt W H p q m t)≠[]∧∀ e∈blockAt W H p q m t,e.w=1∨e.w= -1:=by
  unfold blockAt
  split
  · have h:=gpGuard_props W H (t/3) false (p (t/3))
    exact ⟨by simp [h.1],by intro hh; simp [hh] at h,fun e he=>(h.2 e he).2.2.2.2⟩
  · split
    · have h:=gpProbe_props W H (t/3) (m (t/3))
      exact ⟨by simp [h.1],by intro hh; simp [hh] at h,fun e he=>(h.2 e he).2.2.2.2⟩
    · have h:=gpGuard_props W H (t/3) true (q (t/3))
      exact ⟨by simp [h.1],by intro hh; simp [hh] at h,fun e he=>(h.2 e he).2.2.2.2⟩
theorem blockAt_total_even (W H:Nat) (p q:Nat→Pair) (m:Nat→Nat) (t:Nat):total (blockAt W H p q m t)%2=0:=by
  have h:=blockAt_len_even W H p q m t
  have hh:=total_bounds_parity _ h.2.2
  omega
#print axioms blockAt_x_order
#print axioms blockAt_total_even
end GP2

namespace GP2
open StrictGuard2
def guardOff (t:Nat):Int:=if t%3=0 then 0 else 2
theorem guardOff_bounds (t:Nat):0≤guardOff t∧guardOff t≤2:=by unfold guardOff; split <;> decide
theorem blockAt_y_probe (W H:Nat) (p q:Nat→Pair) (m:Nat→Nat) (t:Nat) (ht:t%3=1):
    ∀ e∈blockAt W H p q m t,(cutPY W H (t/3):Int)≤e.y∧e.y≤(cutPY W H (t/3):Int)+7:=by
  intro e he
  simp [blockAt,ht] at he
  exact ⟨((gpProbe_props W H (t/3) (m (t/3))).2 e he).2.2.1,((gpProbe_props W H (t/3) (m (t/3))).2 e he).2.2.2.1⟩
theorem blockAt_y_guard (W H:Nat) (p q:Nat→Pair) (m:Nat→Nat) (t:Nat) (ht:t%3≠1):
    ∀ e∈blockAt W H p q m t,guardY W H (t/3)+guardOff t≤e.y∧e.y≤guardY W H (t/3)+guardOff t+1:=by
  intro e he
  by_cases hz:t%3=0
  · simp [blockAt,hz] at he
    have h:=((gpGuard_props W H (t/3) false (p (t/3))).2 e he).2.2
    simp [guardOff,hz]
    simp at h
    omega
  · simp [blockAt,hz,ht] at he
    have h:=((gpGuard_props W H (t/3) true (q (t/3))).2 e he).2.2
    simp [guardOff,hz]
    simp at h
    omega
theorem blockAt_guard_neg (W H:Nat) (p q:Nat→Pair) (m:Nat→Nat) (t:Nat) (ht:t%3≠1) (h:t<3*probeN W H):
    ∀ e∈blockAt W H p q m t,e.y<0:=by
  intro e he
  have hh:=(blockAt_y_guard W H p q m t ht e he).2
  have ho:=guardOff_bounds t
  unfold guardY at hh
  omega
theorem blockAt_y_apart (W H:Nat) (p q:Nat→Pair) (m:Nat→Nat) (t u:Nat)
    (ht:t<3*probeN W H) (hu:u<3*probeN W H) (h:t<u):
    (∀ e∈blockAt W H p q m t,∀ f∈blockAt W H p q m u,e.y<f.y)∨
    (∀ e∈blockAt W H p q m t,∀ f∈blockAt W H p q m u,f.y<e.y):=by
  have hK:t/3≤u/3:=Nat.div_le_div_right (Nat.le_of_lt h)
  by_cases hp:t%3=1 <;> by_cases hq:u%3=1
  · have hk:t/3< u/3:=by omega
    obtain ⟨he,hi,hj⟩:=probe_decode W H (t/3) (by omega)
    obtain ⟨he',hi',hj'⟩:=probe_decode W H (u/3) (by omega)
    let i:=t/3/(H+1)
    let j:=t/3%(H+1)
    let r:=u/3/(H+1)
    let s:=u/3%(H+1)
    by_cases hJ:j<s∨(j=s∧i<r)
    · have hh:=py_order W H i j r s hi hi' hJ
      left; intro e he f hf
      have h1:=(blockAt_y_probe W H p q m t hp e he).2
      have h2:=(blockAt_y_probe W H p q m u hq f hf).1
      change e.y≤(py W H i j:Int)+7 at h1
      change (py W H r s:Int)≤f.y at h2
      omega
    · have hR:s<j∨(s=j∧r<i):=by
        by_cases hjj:j=s
        · have hne:i≠r:=by
            intro hur
            have hh1:t/3=i*(H+1)+j:=he
            have hh2:u/3=r*(H+1)+s:=he'
            rw [hur,hjj] at hh1
            omega
          omega
        · omega
      have hh:=py_order W H r s i j hi' hi hR
      right; intro e he f hf
      have h1:=(blockAt_y_probe W H p q m t hp e he).1
      have h2:=(blockAt_y_probe W H p q m u hq f hf).2
      change (py W H i j:Int)≤e.y at h1
      change f.y≤(py W H r s:Int)+7 at h2
      omega
  · right; intro e he f hf
    have hh:=(blockAt_y_probe W H p q m t hp e he).1
    have hz:=blockAt_guard_neg W H p q m u hq hu f hf
    omega
  · left; intro e he f hf
    have hh:=(blockAt_y_probe W H p q m u hq f hf).1
    have hz:=blockAt_guard_neg W H p q m t hp ht e he
    omega
  · left; intro e he f hf
    have hx:=(blockAt_y_guard W H p q m t hp e he).2
    have hy:=(blockAt_y_guard W H p q m u hq f hf).1
    have ho:=guardOff_bounds t; have ho':=guardOff_bounds u
    unfold guardY at hx hy
    by_cases ht':t/3=u/3
    · have h1:t%3=0∧u%3=2:=by omega
      simp [guardOff,h1.1] at hx
      simp [guardOff,h1.2] at hy
      omega
    · omega
theorem roster_pairwise (W H:Nat) (p q:Nat→Pair) (m:Nat→Nat):
    (roster W H p q m).Pairwise apart:=by
  unfold roster
  rw [List.pairwise_map]
  apply List.Pairwise.imp_of_mem _ List.pairwise_lt_range
  intro t u ht hu h
  exact ⟨Or.inl (blockAt_x_order W H p q m t u (List.mem_range.mp ht) (List.mem_range.mp hu) h),blockAt_y_apart W H p q m t u (List.mem_range.mp ht) (List.mem_range.mp hu) h⟩
#print axioms blockAt_y_apart
#print axioms roster_pairwise
end GP2

namespace GP2
open StrictGuard2
def bounded (cells:List Cell) (W H:Nat):Prop:=∀ c∈cells,c.i<W∧c.j<H
def oldRaw (cells:List Cell):List Event:=cells.map raw
def oldJitter (cells:List Cell) (W H:Nat):List Event:=cells.map (jitter W H)
theorem old_filter_bridge (cells:List Cell) (W H:Nat) (p q:Event→Bool)
    (h:∀ c∈cells,p (jitter W H c)=q (raw c)):
    fs (oldJitter cells W H) p=fs (oldRaw cells) q:=by
  unfold fs oldJitter oldRaw
  rw [List.filter_map,List.filter_map,List.map_map,List.map_map,List.filter_congr (by intro c hc; exact h c hc)]
  rfl
theorem old_block_xcut (W H:Nat) (p q:Nat→Pair) (m:Nat→Nat) (t:Nat) (ht:t<3*probeN W H)
    (c:Cell) (hc:c.i<W∧c.j<H) (e:Event) (he:e∈blockAt W H p q m t):
    ((jitter W H c).x<e.x↔c.i<t/3/(H+1))∧(e.x<(jitter W H c).x↔t/3/(H+1)≤c.i):=by
  obtain ⟨hk,hi,hj⟩:=probe_decode W H (t/3) (by omega)
  obtain ⟨hlo,hhi⟩:=blockAt_x W H p q m t e he
  obtain ⟨hoff,hhi'⟩:=offset_bounds t
  have h1:=cutX_gap W H (t/3/(H+1)) (t/3%(H+1)) c.i c.j 0 hj hc.2 (by decide)
  have h2:=cutX_gap W H (t/3/(H+1)) (t/3%(H+1)) c.i c.j 11 hj hc.2 (by decide)
  unfold cutPX at hlo hhi
  change ((oldPX W H c.i c.j:Int)<e.x↔_)∧(e.x<(oldPX W H c.i c.j:Int)↔_)
  have hleft:c.i<t/3/(H+1)→(oldPX W H c.i c.j:Int)<e.x:=by
    intro hh; have h3:=h1.1 hh; omega
  have hright:t/3/(H+1)≤c.i→e.x<(oldPX W H c.i c.j:Int):=by
    intro hh; have h3:=h2.2 hh; omega
  exact ⟨⟨by intro hh; by_cases hx:c.i<t/3/(H+1); exact hx; have hy:=hright (by omega); omega,hleft⟩,
    ⟨by intro hh; by_cases hx:t/3/(H+1)≤c.i; exact hx; have hy:=hleft (by omega); omega,hright⟩⟩
theorem old_probe_ycut (W H:Nat) (p q:Nat→Pair) (m:Nat→Nat) (t:Nat) (ht:t<3*probeN W H) (hp:t%3=1)
    (c:Cell) (hc:c.i<W∧c.j<H) (e:Event) (he:e∈blockAt W H p q m t):
    ((jitter W H c).y<e.y↔c.j<t/3%(H+1))∧(e.y<(jitter W H c).y↔t/3%(H+1)≤c.j):=by
  obtain ⟨hk,hi,hj⟩:=probe_decode W H (t/3) (by omega)
  obtain ⟨hlo,hhi⟩:=blockAt_y_probe W H p q m t hp e he
  have h1:=cutY_gap W H (t/3/(H+1)) (t/3%(H+1)) c.i c.j 0 hi hc.1 (by decide)
  have h2:=cutY_gap W H (t/3/(H+1)) (t/3%(H+1)) c.i c.j 7 hi hc.1 (by decide)
  unfold cutPY at hlo hhi
  change ((oldPY W H c.i c.j:Int)<e.y↔_)∧(e.y<(oldPY W H c.i c.j:Int)↔_)
  have hleft:c.j<t/3%(H+1)→(oldPY W H c.i c.j:Int)<e.y:=by
    intro hh; have h3:=h1.1 hh; omega
  have hright:t/3%(H+1)≤c.j→e.y<(oldPY W H c.i c.j:Int):=by
    intro hh; have h3:=h2.2 hh; omega
  exact ⟨⟨by intro hh; by_cases hx:c.j<t/3%(H+1); exact hx; have hy:=hright (by omega); omega,hleft⟩,
    ⟨by intro hh; by_cases hx:t/3%(H+1)≤c.j; exact hx; have hy:=hleft (by omega); omega,hright⟩⟩
theorem old_separated_block (cells:List Cell) (W H:Nat) (p q:Nat→Pair) (m:Nat→Nat) (t:Nat) (ht:t<3*probeN W H)
    (hC:bounded cells W H):separatedPoints (oldJitter cells W H) (blockAt W H p q m t):=by
  intro f hf
  obtain ⟨c,hc,rfl⟩:=List.mem_map.mp hf
  constructor
  · by_cases h:c.i<t/3/(H+1)
    · exact Or.inl (fun e he=>(old_block_xcut W H p q m t ht c (hC c hc) e he).1.mpr h)
    · exact Or.inr (fun e he=>(old_block_xcut W H p q m t ht c (hC c hc) e he).2.mpr (by omega))
  · by_cases hp:t%3=1
    · by_cases h:c.j<t/3%(H+1)
      · exact Or.inl (fun e he=>(old_probe_ycut W H p q m t ht hp c (hC c hc) e he).1.mpr h)
      · exact Or.inr (fun e he=>(old_probe_ycut W H p q m t ht hp c (hC c hc) e he).2.mpr (by omega))
    · right; intro e he
      have h:=blockAt_guard_neg W H p q m t hp ht e he
      change e.y<(oldPY W H c.i c.j:Int)
      omega
theorem side_cut (x a:Int) (r i:Nat) (h1:x<a↔r<i) (h2:a<x↔i≤r) (L:Bool):
    side x a L=(decide ((r:Int)<(i:Int))==L):=by
  rw [Bool.eq_iff_iff]
  cases L
  · simp [side,h2]
  · simp [side,h1]
theorem old_probe_quad (cells:List Cell) (W H:Nat) (p q:Nat→Pair) (m:Nat→Nat) (t:Nat) (ht:t<3*probeN W H) (hp:t%3=1)
    (hC:bounded cells W H) (e:Event) (he:e∈blockAt W H p q m t) (L B:Bool):
    quad (oldJitter cells W H) e.x e.y L B=halfQuad (oldRaw cells) (Int.ofNat (t/3/(H+1))) (Int.ofNat (t/3%(H+1))) L B:=by
  unfold quad halfQuad
  apply old_filter_bridge
  intro c hc
  obtain ⟨hx,hx'⟩:=old_block_xcut W H p q m t ht c (hC c hc) e he
  obtain ⟨hy,hy'⟩:=old_probe_ycut W H p q m t ht hp c (hC c hc) e he
  change (side (jitter W H c).x e.x L&&side (jitter W H c).y e.y B)=_
  rw [side_cut _ _ c.i _ hx hx',side_cut _ _ c.j _ hy hy']
  rfl
theorem old_x_side (cells:List Cell) (W H:Nat) (p q:Nat→Pair) (m:Nat→Nat) (t:Nat) (ht:t<3*probeN W H)
    (hC:bounded cells W H) (e:Event) (he:e∈blockAt W H p q m t) (L:Bool):
    xs (oldJitter cells W H) e.x L=fs (oldRaw cells) (fun f=>decide (f.x<(Int.ofNat (t/3/(H+1))))==L):=by
  unfold xs
  apply old_filter_bridge
  intro c hc
  obtain ⟨hx,hx'⟩:=old_block_xcut W H p q m t ht c (hC c hc) e he
  exact side_cut _ _ c.i _ hx hx' L
theorem old_anchor_quad (cells:List Cell) (W H:Nat) (hC:bounded cells W H) (e:Cell) (he:e∈cells) (L B:Bool):
    quad (oldJitter cells W H) (jitter W H e).x (jitter W H e).y L B=
      halfQuad (oldRaw cells) (Int.ofNat (e.i+(if B then 1 else 0))) (Int.ofNat (e.j+(if L then 0 else 1))) L B:=by
  unfold quad halfQuad
  apply old_filter_bridge
  intro c hc
  have hh:=jitter_quadrant W H c e (hC c hc) (hC e he) L B
  rw [hh]
  change ((decide (c.i<e.i+(if B then 1 else 0))==L)&&(decide (c.j<e.j+(if L then 0 else 1))==B))=
    ((decide ((c.i:Int)<Int.ofNat (e.i+(if B then 1 else 0)))==L)&&(decide ((c.j:Int)<Int.ofNat (e.j+(if L then 0 else 1)))==B))
  simp only [Int.ofNat_eq_natCast,Int.ofNat_lt]
theorem old_jitter_cap (cells:List Cell) (W H:Nat) (hC:bounded cells W H) (h:fullCap (oldRaw cells)):
    anchorCap (oldJitter cells W H):=by
  intro e he L B
  obtain ⟨c,hc,rfl⟩:=List.mem_map.mp he
  rw [old_anchor_quad cells W H hC c hc L B]
  exact h _ _ _ _
#print axioms old_separated_block
#print axioms old_probe_quad
#print axioms old_x_side
#print axioms old_jitter_cap
end GP2

namespace GP2
open StrictGuard2
def core (cells:List Cell) (W H:Nat) (p q:Nat→Pair) (m:Nat→Nat):List Event:=
  oldJitter cells W H++(roster W H p q m).flatten
def prefixEven (cells:List Cell):Prop:=
  ∀ a:Int,∀ L:Bool,fs (oldRaw cells) (fun e=>decide (e.x<a)==L)%2=0
theorem roster_mem (W H:Nat) (p q:Nat→Pair) (m:Nat→Nat) (t:Nat) (ht:t<3*probeN W H):
    blockAt W H p q m t∈roster W H p q m:=List.mem_map.mpr ⟨t,List.mem_range.mpr ht,rfl⟩
theorem roster_even (W H:Nat) (p q:Nat→Pair) (m:Nat→Nat) :
    ∀ b∈roster W H p q m,total b%2=0:=by
  intro b hb; obtain ⟨t,ht,rfl⟩:=List.mem_map.mp hb; exact blockAt_total_even _ _ _ _ _ _
theorem core_guard (cells:List Cell) (W H:Nat) (p q:Nat→Pair) (m:Nat→Nat) (t:Nat) (ht:t<3*probeN W H) (hG:t%3≠1)
    (hC:bounded cells W H) (hp:prefixEven cells) (hc:anchorCap (core cells W H p q m)) (hbal:total (core cells W H p q m)=0):
    total (blockAt W H p q m t)=0∧∀ L,∃ e∈blockAt W H p q m t,(∀ f∈blockAt W H p q m t,side f.x e.x L=false)∧xs (core cells W H p q m) e.x L=0:=by
  apply guard_extreme_in_parts (oldJitter cells W H) (roster W H p q m) (blockAt W H p q m t)
    (roster_mem _ _ _ _ _ _ ht) (blockAt_len_even _ _ _ _ _ _).2.1 (roster_pairwise _ _ _ _ _)
    (old_separated_block cells W H p q m t ht hC) _ _ (roster_even _ _ _ _ _) hc hbal
  · intro e he f hf
    have h:=blockAt_guard_neg _ _ _ _ _ _ hG ht e he
    obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hf
    change e.y<(oldPY W H a.i a.j:Int)
    omega
  · intro e he L
    rw [old_x_side cells W H p q m t ht hC e he L]
    exact hp _ _
theorem blockAt_left (W H:Nat) (p q:Nat→Pair) (m:Nat→Nat) (k:Nat):blockAt W H p q m (3*k)=gpGuard W H k false (p k):=by
  unfold blockAt; simp [show 3*k%3=0 by omega,show 3*k/3=k by omega]
theorem blockAt_probe (W H:Nat) (p q:Nat→Pair) (m:Nat→Nat) (k:Nat):blockAt W H p q m (3*k+1)=gpProbe W H k (m k):=by
  unfold blockAt; simp [show (3*k+1)%3=1 by omega,show (3*k+1)/3=k by omega]
theorem blockAt_right (W H:Nat) (p q:Nat→Pair) (m:Nat→Nat) (k:Nat):blockAt W H p q m (3*k+2)=gpGuard W H k true (q k):=by
  unfold blockAt; simp [show (3*k+2)%3=2 by omega,show (3*k+2)/3=k by omega]
def beforePart (W H:Nat) (p q:Nat→Pair) (m:Nat→Nat) (k:Nat):List Event:=
  ((List.range (3*k)).map (blockAt W H p q m)).flatten
def afterPart (W H:Nat) (p q:Nat→Pair) (m:Nat→Nat) (k:Nat):List Event:=
  ((List.range (3*probeN W H-(3*k+3))).map (fun j=>blockAt W H p q m (3*k+3+j))).flatten
theorem roster_split (W H:Nat) (p q:Nat→Pair) (m:Nat→Nat) (k:Nat) (hk:k<probeN W H):
    (roster W H p q m).flatten=beforePart W H p q m k++blockAt W H p q m (3*k)++blockAt W H p q m (3*k+1)++blockAt W H p q m (3*k+2)++afterPart W H p q m k:=by
  unfold roster beforePart afterPart
  rw [show 3*probeN W H=(3*k+3)+(3*probeN W H-(3*k+3)) by omega,List.range_add,List.map_append,List.flatten_append,List.range_add]
  simp [List.map_append,List.flatten_append,List.map_map,Function.comp_def,List.append_assoc]
  rw [show List.range 3=[0,1,2] by decide]
  simp [List.append_assoc]
#print axioms core_guard
#print axioms roster_split
end GP2

namespace GP2
open StrictGuard2
theorem core_probe_zero (cells:List Cell) (W H:Nat) (p q:Nat→Pair) (m:Nat→Nat) (k:Nat) (hk:k<probeN W H)
    (hC:bounded cells W H) (hp:prefixEven cells) (hc:anchorCap (core cells W H p q m)) (hbal:total (core cells W H p q m)=0):
    total (blockAt W H p q m (3*k+1))=0:=by
  have hT:3*k<3*probeN W H:=by omega
  have hU:3*k+2<3*probeN W H:=by omega
  obtain ⟨hL,hA⟩:=core_guard cells W H p q m (3*k) hT (by omega) hC hp hc hbal
  obtain ⟨hR,hB⟩:=core_guard cells W H p q m (3*k+2) hU (by omega) hC hp hc hbal
  obtain ⟨a,ha,hma,hxa⟩:=hA true
  obtain ⟨b,hb,hmb,hxb⟩:=hB true
  have hs:core cells W H p q m=oldJitter cells W H++beforePart W H p q m k++blockAt W H p q m (3*k)++
      blockAt W H p q m (3*k+1)++blockAt W H p q m (3*k+2)++afterPart W H p q m k:=by
    unfold core; rw [roster_split W H p q m k hk]; simp [List.append_assoc]
  rw [hs] at hxa hxb
  apply probe_bracket_triplet (beforePart W H p q m k) _ _ _ (afterPart W H p q m k) (oldJitter cells W H) a b ha hb
    (left_min_bound _ _ hma) (left_min_bound _ _ hmb)
    (blockAt_x_order _ _ _ _ _ _ _ hT (by omega) (by omega))
    (blockAt_x_order _ _ _ _ _ _ _ (by omega) hU (by omega))
    (blockAt_x_order _ _ _ _ _ _ _ hT hU (by omega)) _ _ _ hL hxa hxb
  · intro e he
    obtain ⟨l,hl,he⟩:=List.mem_flatten.mp he
    obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hl
    have hh:=List.mem_range.mp hj
    exact blockAt_x_order _ _ _ _ _ j (3*k) (by omega) hT hh e he a ha
  · intro e he
    obtain ⟨l,hl,he⟩:=List.mem_flatten.mp he
    obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hl
    have hh:=List.mem_range.mp hj
    have hJ:3*k+3+j<3*probeN W H:=by omega
    have hE:=blockAt_x_order _ _ _ _ _ (3*k+2) (3*k+3+j) hU hJ (by omega) b hb e he
    omega
  · intro e he
    obtain ⟨c,hc,rfl⟩:=List.mem_map.mp he
    obtain ⟨hax,hax'⟩:=old_block_xcut W H p q m (3*k) hT c (hC c hc) a ha
    obtain ⟨hbx,hbx'⟩:=old_block_xcut W H p q m (3*k+2) hU c (hC c hc) b hb
    have hK:3*k/3=(3*k+2)/3:=by omega
    by_cases h:c.i<3*k/3/(H+1)
    · exact Or.inl (hax.mpr h)
    · have h':(3*k+2)/3/(H+1)≤c.i:=by rw [←hK]; omega
      have hR:=hbx'.mpr h'
      exact Or.inr (by omega)
#print axioms core_probe_zero
end GP2

namespace GP2
open StrictGuard2
def allZero (parts:List (List Event)):Prop:=∀ b∈parts,total b=0
theorem core_all_zero (cells:List Cell) (W H:Nat) (p q:Nat→Pair) (m:Nat→Nat)
    (hC:bounded cells W H) (hp:prefixEven cells) (hc:anchorCap (core cells W H p q m)) (hb:total (core cells W H p q m)=0):
    allZero (roster W H p q m):=by
  intro b hg
  obtain ⟨t,ht,rfl⟩:=List.mem_map.mp hg
  have hT:=List.mem_range.mp ht
  by_cases hG:t%3=1
  · have hh:t=3*(t/3)+1:=by omega
    have hk:t/3<probeN W H:=by omega
    have hZ:=core_probe_zero cells W H p q m (t/3) hk hC hp hc hb
    rwa [←hh] at hZ
  · exact (core_guard cells W H p q m t hT hG hC hp hc hb).1
theorem flatten_total_zero (l:List (List Event)) (h:allZero l):total l.flatten=0:=by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    rw [List.flatten_cons,total_append,h a (by simp),ih (by intro e he; exact h e (by simp [he]))]
    decide
theorem old_total_eq (cells:List Cell) (W H:Nat):
    total (oldJitter cells W H)=total (oldRaw cells):=by simp [total,oldJitter,oldRaw,List.map_map,Function.comp_def,jitter,raw]
theorem core_total_eq (cells:List Cell) (W H:Nat) (p q:Nat→Pair) (m:Nat→Nat) (h:allZero (roster W H p q m)):
    total (core cells W H p q m)=total (oldRaw cells):=by
  rw [core,total_append,flatten_total_zero _ h,old_total_eq]; omega
theorem core_outside_cap (cells:List Cell) (W H:Nat) (p q:Nat→Pair) (m:Nat→Nat) (t:Nat) (ht:t<3*probeN W H)
    (hC:bounded cells W H) (hZ:allZero (roster W H p q m)) (hc:anchorCap (core cells W H p q m)):
    ∀ e∈blockAt W H p q m t,∀ L B,cap (quad (oldJitter cells W H) e.x e.y L B):=by
  let b:=blockAt W H p q m t
  have hmem:b∈roster W H p q m:=roster_mem _ _ _ _ _ _ ht
  obtain ⟨pre,post,hs⟩:=List.mem_iff_append.mp hmem
  have hp:=(roster_pairwise W H p q m)
  rw [hs] at hp
  obtain ⟨hPre,hPost⟩:=apart_context pre post b hp
  have hSep:separatedPoints ((oldJitter cells W H++pre.flatten)++post.flatten) b:=
    separated_append _ _ _ (separated_append _ _ _ (old_separated_block cells W H p q m t ht hC) (separated_flatten pre b hPre)) (separated_flatten post b hPost)
  have hcap:anchorCap (oldJitter cells W H++pre.flatten++b++post.flatten):=by
    rw [core,hs,List.flatten_append,List.flatten_cons] at hc
    simpa [List.append_assoc] using hc
  have hne:b≠[]:=(blockAt_len_even _ _ _ _ _ _).2.1
  intro e he L B
  have hh:=exterior_cap_split (oldJitter cells W H++pre.flatten) b post.flatten hSep hne hcap e he L B
  have hP:=flat_quad_zero pre b e he L B hPre (by intro a ha; apply hZ; rw [hs]; simp [ha])
  have hQ:=flat_quad_zero post b e he L B hPost (by intro a ha; apply hZ; rw [hs]; simp [ha])
  rw [quad_append,quad_append,hP,hQ] at hh
  simpa using hh
theorem core_block_quad (cells:List Cell) (W H:Nat) (p q:Nat→Pair) (m:Nat→Nat) (t:Nat) (ht:t<3*probeN W H)
    (hZ:allZero (roster W H p q m)) (e:Event) (he:e∈blockAt W H p q m t) (L B:Bool):
    quad (core cells W H p q m) e.x e.y L B=quad (oldJitter cells W H) e.x e.y L B+quad (blockAt W H p q m t) e.x e.y L B:=by
  let b:=blockAt W H p q m t
  have hmem:b∈roster W H p q m:=roster_mem _ _ _ _ _ _ ht
  obtain ⟨pre,post,hs⟩:=List.mem_iff_append.mp hmem
  have hp:=roster_pairwise W H p q m
  rw [hs] at hp
  obtain ⟨hPre,hPost⟩:=apart_context pre post b hp
  have hP:=flat_quad_zero pre b e he L B hPre (by intro a ha; apply hZ; rw [hs]; simp [ha])
  have hQ:=flat_quad_zero post b e he L B hPost (by intro a ha; apply hZ; rw [hs]; simp [ha])
  rw [core,hs,List.flatten_append,List.flatten_cons]
  simp only [quad_append]
  change _=quad (oldJitter cells W H) e.x e.y L B+quad b e.x e.y L B
  rw [hP,hQ]; omega
theorem core_probe_caps (cells:List Cell) (W H:Nat) (p q:Nat→Pair) (m:Nat→Nat)
    (hC:bounded cells W H) (hZ:allZero (roster W H p q m)) (hc:anchorCap (core cells W H p q m)):
    ∀ i≤W,∀ j≤H,∀ L B,cap (halfQuad (oldRaw cells) i j L B):=by
  intro i hi j hj L B
  let k:=i*(H+1)+j
  have hk:k<probeN W H:=probe_index W H i j hi hj
  let t:=3*k+1
  have ht:t<3*probeN W H:=by unfold t; omega
  have hp:t%3=1:=by unfold t; omega
  obtain ⟨e,he,hE⟩:=block_extreme_exists (blockAt W H p q m t) (blockAt_len_even _ _ _ _ _ _).2.1 L
  have hh:=core_outside_cap cells W H p q m t ht hC hZ hc e he L B
  rw [old_probe_quad cells W H p q m t ht hp hC e he L B] at hh
  have hdiv:k/(H+1)=i:=by unfold k; rw [Nat.mul_comm i,Nat.mul_add_div (by omega),Nat.div_eq_of_lt (by omega),Nat.add_zero]
  have hmod:k%(H+1)=j:=by unfold k; rw [Nat.mul_comm i,Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega)]
  have hT:t/3=k:=by unfold t; omega
  rw [hT,hdiv,hmod] at hh
  exact hh
theorem old_bounded_full (cells:List Cell) (W H:Nat) (hC:bounded cells W H)
    (h:∀ i≤W,∀ j≤H,∀ L B,cap (halfQuad (oldRaw cells) i j L B)):
    fullCap (oldRaw cells):=by
  intro a b L B
  let i:=min a.toNat W
  let j:=min b.toNat H
  have hi:i≤W:=Nat.min_le_right _ _
  have hj:j≤H:=Nat.min_le_right _ _
  have hh:halfQuad (oldRaw cells) a b L B=halfQuad (oldRaw cells) i j L B:=by
    unfold halfQuad
    apply fs_congr
    intro e he
    obtain ⟨c,hc,rfl⟩:=List.mem_map.mp he
    obtain ⟨hcx,hcy⟩:=hC c hc
    have hx:(c.i:Int)<a↔(c.i:Int)<i:=by unfold i; omega
    have hy:(c.j:Int)<b↔(c.j:Int)<j:=by unfold j; omega
    simp [raw,hx,hy]
  rw [hh]
  exact h i hi j hj L B
#print axioms core_all_zero
#print axioms core_block_quad
#print axioms core_probe_caps
#print axioms old_bounded_full
end GP2

namespace GP2
open StrictGuard2
def prefixZero (cells:List Cell):Prop:=∀ a:Int,∀ L:Bool,fs (oldRaw cells) (fun e=>decide (e.x<a)==L)=0
def checkerGrid (cells:List Cell) (W H:Nat):Prop:=
  ∀ i≤W,∀ j≤H,∀ L B,halfQuad (oldRaw cells) i j L B=checker (halfQuad (oldRaw cells) i j true true) L B
def configOK (cells:List Cell) (W H:Nat) (p q:Nat→Pair) (m:Nat→Nat):Prop:=
  ∀ k<probeN W H,(p k).1≠(p k).2∧(q k).1≠(q k).2∧m k∈masksFor (halfQuad (oldRaw cells) (Int.ofNat (k/(H+1))) (Int.ofNat (k%(H+1))) true true)
theorem core_allZero_of_config (cells:List Cell) (W H:Nat) (p q:Nat→Pair) (m:Nat→Nat)
    (hM:∀ k<probeN W H,m k<256) (hF:fullCap (oldRaw cells)) (h:configOK cells W H p q m):
    allZero (roster W H p q m):=by
  intro b hb
  obtain ⟨t,ht,rfl⟩:=List.mem_map.mp hb
  have hT:=List.mem_range.mp ht
  let k:=t/3
  have hk:k<probeN W H:=by unfold k; omega
  obtain ⟨hP,hQ,hM'⟩:=h k hk
  have htz:t=3*k+t%3:=by unfold k; omega
  have hCases:t%3=0∨t%3=1∨t%3=2:=by omega
  rcases hCases with hr|hr|hr
  · rw [hr] at htz
    rw [htz,Nat.add_zero,blockAt_left,gpGuard_total]
    exact (pair_zero_iff _).mpr hP
  · rw [hr] at htz
    rw [htz,blockAt_probe]
    exact ((gpProbe_lookup W H k (m k) _ (hF _ _ _ _) (hM k hk)).mpr hM').1
  · rw [hr] at htz
    rw [htz,blockAt_right,gpGuard_total]
    exact (pair_zero_iff _).mpr hQ
theorem apart_single_of_separated (old b:List Event) (h:separatedPoints old b) (e:Event) (he:e∈old):apart b [e]:=by
  obtain ⟨hx,hy⟩:=h e he
  constructor
  · rcases hx with hx|hx
    · right; intro f hf a ha; have hh:a=e:=List.mem_singleton.mp ha; subst a; exact hx f hf
    · left; intro f hf a ha; have hh:a=e:=List.mem_singleton.mp ha; subst a; exact hx f hf
  · rcases hy with hy|hy
    · right; intro f hf a ha; have hh:a=e:=List.mem_singleton.mp ha; subst a; exact hy f hf
    · left; intro f hf a ha; have hh:a=e:=List.mem_singleton.mp ha; subst a; exact hy f hf
theorem core_old_quad (cells:List Cell) (W H:Nat) (p q:Nat→Pair) (m:Nat→Nat) (hc:bounded cells W H)
    (hZ:allZero (roster W H p q m)) (e:Event) (he:e∈oldJitter cells W H) (L B:Bool):
    quad (core cells W H p q m) e.x e.y L B=quad (oldJitter cells W H) e.x e.y L B:=by
  rw [core,quad_append]
  have hh:=flat_quad_zero (roster W H p q m) [e] e (by simp) L B
    (by intro a ha; obtain ⟨t,ht,rfl⟩:=List.mem_map.mp ha; exact apart_single_of_separated _ _ (old_separated_block cells W H p q m t (List.mem_range.mp ht) hc) e he) hZ
  rw [hh]; omega
theorem two_cap (a b:Event) (ha:a.w=1∨a.w= -1) (hb:b.w=1∨b.w= -1):anchorCap [a,b]:=by
  intro e he L B
  simp at he
  rcases he with h|h
  · subst e
    unfold quad
    rw [fs_cons,fs_cons]
    have hs:side a.x a.x L=false:=by cases L <;> simp [side]
    rw [hs]
    cases h:side b.x a.x L&&side b.y a.y B <;> simp [fs,cap] <;> omega
  · subst e
    unfold quad
    rw [fs_cons,fs_cons]
    have hs:side b.x b.x L=false:=by cases L <;> simp [side]
    rw [hs]
    cases h:side a.x b.x L&&side a.y b.y B <;> simp [fs,cap] <;> omega
theorem guard_local_cap (W H k:Nat) (r:Bool) (p:Pair) (_hp:p.1≠p.2):
    anchorCap (gpGuard W H k r p):=by
  unfold gpGuard
  apply two_cap
  · change sign p.1=1∨sign p.1= -1; cases p.1 <;> decide
  · change sign p.2=1∨sign p.2= -1; cases p.2 <;> decide
theorem old_guard_out_zero (cells:List Cell) (W H:Nat) (p q:Nat→Pair) (m:Nat→Nat) (t:Nat) (ht:t<3*probeN W H) (hg:t%3≠1)
    (hC:bounded cells W H) (hP:prefixZero cells) (e:Event) (he:e∈blockAt W H p q m t) (L B:Bool):
    quad (oldJitter cells W H) e.x e.y L B=0:=by
  have hh:=quad_above (oldJitter cells W H) e.x e.y L (by
    intro f hf; obtain ⟨c,hc,rfl⟩:=List.mem_map.mp hf
    have h:=blockAt_guard_neg W H p q m t hg ht e he
    change e.y<(oldPY W H c.i c.j:Int); omega)
  cases B
  · rw [hh.1,old_x_side cells W H p q m t ht hC e he L]; exact hP _ _
  · exact hh.2
theorem core_cap_forward (cells:List Cell) (W H:Nat) (p q:Nat→Pair) (m:Nat→Nat)
    (hC:bounded cells W H) (hp:prefixEven cells) (hM:∀ k<probeN W H,m k<256)
    (hChk:fullCap (oldRaw cells)→checkerGrid cells W H)
    (hbal:total (core cells W H p q m)=0) (hc:anchorCap (core cells W H p q m)):
    total (oldRaw cells)=0∧fullCap (oldRaw cells)∧configOK cells W H p q m:=by
  have hZ:=core_all_zero cells W H p q m hC hp hc hbal
  have hF:=old_bounded_full cells W H hC (core_probe_caps cells W H p q m hC hZ hc)
  have hCheck:=hChk hF
  have hTot:=core_total_eq cells W H p q m hZ
  refine ⟨by omega,hF,?_⟩
  intro k hk
  have hL:=hZ _ (roster_mem W H p q m (3*k) (by omega))
  have hR:=hZ _ (roster_mem W H p q m (3*k+2) (by omega))
  rw [blockAt_left,gpGuard_total] at hL
  rw [blockAt_right,gpGuard_total] at hR
  refine ⟨(pair_zero_iff _).mp hL,(pair_zero_iff _).mp hR,?_⟩
  let t:=3*k+1
  have ht:t<3*probeN W H:=by unfold t; omega
  have ht1:t%3=1:=by unfold t; omega
  have ht2:t/3=k:=by unfold t; omega
  let i:=k/(H+1)
  let j:=k%(H+1)
  obtain ⟨_,hi,hj⟩:=probe_decode W H k hk
  let z:=halfQuad (oldRaw cells) i j true true
  have hZP:=hZ _ (roster_mem W H p q m t ht)
  have hEq:blockAt W H p q m t=gpProbe W H k (m k):=blockAt_probe _ _ _ _ _ _
  have hLoc:localCap z (gpProbe W H k (m k)):=by
    intro e he L B
    have he':e∈blockAt W H p q m t:=by rw [hEq]; exact he
    have hh:=hc e (List.mem_append.mpr (Or.inr (List.mem_flatten.mpr ⟨_,roster_mem _ _ _ _ _ _ ht,he'⟩))) L B
    rw [core_block_quad _ _ _ _ _ _ _ ht hZ e he' L B,hEq,old_probe_quad cells W H p q m t ht ht1 hC e he' L B,ht2] at hh
    have hCh:halfQuad (oldRaw cells) (Int.ofNat (k/(H+1))) (Int.ofNat (k%(H+1))) L B=checker z L B:=hCheck i hi j hj L B
    rw [hCh] at hh
    change cap (quad (gpProbe W H k (m k)) e.x e.y L B+checker z L B)
    unfold cap at *
    omega
  rw [hEq] at hZP
  exact (gpProbe_lookup W H k (m k) z (hF _ _ _ _) (hM k hk)).mp ⟨hZP,hLoc⟩
#print axioms core_allZero_of_config
#print axioms core_cap_forward
end GP2

namespace GP2
open StrictGuard2
theorem core_cap_backward (cells:List Cell) (W H:Nat) (p q:Nat→Pair) (m:Nat→Nat)
    (hC:bounded cells W H) (hM:∀ k<probeN W H,m k<256)
    (hChk:checkerGrid cells W H) (hP:prefixZero cells)
    (hF:fullCap (oldRaw cells)) (hT:total (oldRaw cells)=0) (hOK:configOK cells W H p q m):
    total (core cells W H p q m)=0∧anchorCap (core cells W H p q m):=by
  have hZ:=core_allZero_of_config cells W H p q m hM hF hOK
  refine ⟨by rw [core_total_eq _ _ _ _ _ _ hZ,hT],?_⟩
  intro e he L B
  have he':e∈oldJitter cells W H++(roster W H p q m).flatten:=he
  rcases List.mem_append.mp he' with heOld|hePad
  · rw [core_old_quad cells W H p q m hC hZ e heOld L B]
    exact old_jitter_cap cells W H hC hF e heOld L B
  · obtain ⟨b,hb,heB⟩:=List.mem_flatten.mp hePad
    obtain ⟨t,ht,rfl⟩:=List.mem_map.mp hb
    have hT':t<3*probeN W H:=List.mem_range.mp ht
    rw [core_block_quad cells W H p q m t hT' hZ e heB L B]
    let k:=t/3
    have hk:k<probeN W H:=by unfold k; omega
    obtain ⟨hP',hQ,hm⟩:=hOK k hk
    by_cases hg:t%3=1
    · have ht':t=3*k+1:=by unfold k; omega
      have hEq:blockAt W H p q m t=gpProbe W H k (m k):=by rw [ht',blockAt_probe]
      have heP:e∈gpProbe W H k (m k):=by rwa [hEq] at heB
      let i:=k/(H+1); let j:=k%(H+1)
      obtain ⟨_,hi,hj⟩:=probe_decode W H k hk
      let z:=halfQuad (oldRaw cells) i j true true
      have hCh:halfQuad (oldRaw cells) (Int.ofNat (k/(H+1))) (Int.ofNat (k%(H+1))) L B=checker z L B:=hChk i hi j hj L B
      have hLoc:=((gpProbe_lookup W H k (m k) z (hF _ _ _ _) (hM k hk)).mpr hm).2 e heP L B
      rw [old_probe_quad cells W H p q m t hT' hg hC e heB L B,hEq]
      change cap (halfQuad (oldRaw cells) (Int.ofNat (k/(H+1))) (Int.ofNat (k%(H+1))) L B+quad (gpProbe W H k (m k)) e.x e.y L B)
      rw [hCh]
      unfold cap at *; omega
    · rw [old_guard_out_zero cells W H p q m t hT' hg hC hP e heB L B]
      simp only [Int.zero_add]
      by_cases hL:t%3=0
      · have ht':t=3*k:=by unfold k; omega
        have hEq:blockAt W H p q m t=gpGuard W H k false (p k):=by rw [ht',blockAt_left]
        rw [hEq] at heB ⊢
        exact guard_local_cap _ _ _ _ _ hP' e heB L B
      · have ht':t=3*k+2:=by unfold k; omega
        have hEq:blockAt W H p q m t=gpGuard W H k true (q k):=by rw [ht',blockAt_right]
        rw [hEq] at heB ⊢
        exact guard_local_cap _ _ _ _ _ hQ e heB L B
theorem core_cap_equiv (cells:List Cell) (W H:Nat) (p q:Nat→Pair) (m:Nat→Nat)
    (hC:bounded cells W H) (hp:prefixEven cells) (hM:∀ k<probeN W H,m k<256)
    (hChk:fullCap (oldRaw cells)→checkerGrid cells W H) (hP:fullCap (oldRaw cells)→prefixZero cells):
    (total (core cells W H p q m)=0∧anchorCap (core cells W H p q m))↔
      total (oldRaw cells)=0∧fullCap (oldRaw cells)∧configOK cells W H p q m:=by
  constructor
  · rintro ⟨hb,hc⟩; exact core_cap_forward cells W H p q m hC hp hM hChk hb hc
  · rintro ⟨ht,hf,h⟩; exact core_cap_backward cells W H p q m hC hM (hChk hf) (hP hf) hf ht h
#print axioms core_cap_backward
#print axioms core_cap_equiv
end GP2

namespace GP2
open StrictGuard2
theorem core_roster_len (W H:Nat) (p q:Nat→Pair) (m:Nat→Nat):
    ∀ n:Nat,((List.range (3*n)).map (blockAt W H p q m)).flatten.length=12*n:=by
  intro n
  induction n with
  | zero=>rfl
  | succ n ih=>
    rw [show 3*(n+1)=3*n+3 by omega,List.range_add,List.map_append,List.flatten_append,List.length_append,ih]
    simp [show List.range 3=[0,1,2] by decide,blockAt_left,blockAt_probe,blockAt_right,
      (gpGuard_props W H n false (p n)).1,(gpGuard_props W H n true (q n)).1,(gpProbe_props W H n (m n)).1]
    omega
theorem core_len (cells:List Cell) (W H:Nat) (p q:Nat→Pair) (m:Nat→Nat):
    (core cells W H p q m).length=cells.length+12*probeN W H:=by
  unfold core oldJitter roster
  rw [List.length_append,List.length_map,core_roster_len]
def gpBox (W H:Nat):Int:=Int.ofNat (stride W H*(W+1)+stride W H*(H+1)+1)
theorem cutPX_box (W H k:Nat) (hk:k<probeN W H):(cutPX W H k:Int)+11<gpBox W H:=by
  obtain ⟨he,hi,hj⟩:=probe_decode W H k hk
  have h:=Nat.mul_le_mul_left (stride W H) hi
  have hh:W+H+20+30*(H+1)+12<stride W H:=by unfold stride; omega
  have hN:cutPX W H k+11<stride W H*(W+1)+stride W H*(H+1)+1:=by
    unfold cutPX px; simp only [Nat.mul_add,Nat.mul_one] at *; omega
  have hI:=Int.ofNat_lt.mpr hN
  simpa [gpBox,Int.ofNat_eq_natCast] using hI
theorem cutPY_box (W H k:Nat) (hk:k<probeN W H):(cutPY W H k:Int)+7<gpBox W H:=by
  obtain ⟨he,hi,hj⟩:=probe_decode W H k hk
  have h:=Nat.mul_le_mul_left (stride W H) hj
  have hh:W+H+20+30*(W+1)+8<stride W H:=by unfold stride; omega
  have hN:cutPY W H k+7<stride W H*(W+1)+stride W H*(H+1)+1:=by
    unfold cutPY py; simp only [Nat.mul_add,Nat.mul_one] at *; omega
  have hI:=Int.ofNat_lt.mpr hN
  simpa [gpBox,Int.ofNat_eq_natCast] using hI
theorem blockAt_box_sign (W H:Nat) (p q:Nat→Pair) (m:Nat→Nat) (t:Nat) (ht:t<3*probeN W H):
    ∀ e∈blockAt W H p q m t,e.x<gpBox W H∧e.y<gpBox W H∧(e.w=1∨e.w= -1):=by
  intro e he
  have hx:=(blockAt_x W H p q m t e he).2
  have ho:=offset_bounds t
  have hb:=cutPX_box W H (t/3) (by omega)
  have hs:=(blockAt_len_even _ _ _ _ _ _).2.2 e he
  refine ⟨by omega,?_,hs⟩
  by_cases hp:t%3=1
  · have hy:=(blockAt_y_probe _ _ _ _ _ t hp e he).2
    have h:=cutPY_box W H (t/3) (by omega)
    omega
  · have h:=blockAt_guard_neg _ _ _ _ _ t hp ht e he
    have hh:0<gpBox W H:=by unfold gpBox; simp only [Int.ofNat_eq_natCast]; omega
    omega
theorem core_box_sign (cells:List Cell) (W H:Nat) (p q:Nat→Pair) (m:Nat→Nat)
    (hC:bounded cells W H) (hs:∀ c∈cells,c.w=1∨c.w= -1):
    ∀ e∈core cells W H p q m,e.x<gpBox W H∧e.y<gpBox W H∧(e.w=1∨e.w= -1):=by
  intro e he
  rcases List.mem_append.mp he with he|he
  · obtain ⟨c,hc,rfl⟩:=List.mem_map.mp he
    obtain ⟨hi,hj⟩:=hC c hc
    have h1:=Nat.mul_le_mul_left (stride W H) (show c.i+1≤W by omega)
    have h2:=Nat.mul_le_mul_left (stride W H) (show c.j+1≤H by omega)
    have h3:=stride_bounds W H
    change (oldPX W H c.i c.j:Int)<gpBox W H∧(oldPY W H c.i c.j:Int)<gpBox W H∧_
    have hX:oldPX W H c.i c.j<stride W H*(W+1)+stride W H*(H+1)+1:=by unfold oldPX; simp only [Nat.mul_add,Nat.mul_one] at *; omega
    have hY:oldPY W H c.i c.j<stride W H*(W+1)+stride W H*(H+1)+1:=by unfold oldPY; simp only [Nat.mul_add,Nat.mul_one] at *; omega
    exact ⟨by simpa [gpBox,Int.ofNat_eq_natCast] using (Int.ofNat_lt.mpr hX),by simpa [gpBox,Int.ofNat_eq_natCast] using (Int.ofNat_lt.mpr hY),hs c hc⟩
  · obtain ⟨b,hb,he⟩:=List.mem_flatten.mp he
    obtain ⟨t,ht,rfl⟩:=List.mem_map.mp hb
    exact blockAt_box_sign _ _ _ _ _ _ (List.mem_range.mp ht) e he
#print axioms core_len
#print axioms core_box_sign
end GP2

namespace GP2
open StrictGuard2
def padF (cells:List Cell) (W H:Nat):Nat:=cells.length+12*probeN W H+6
def cloud (cells:List Cell) (W H:Nat) (p q:Nat→Pair) (m:Nat→Nat) (a b c d:Bool) (s:Nat→Bool):List Event:=
  (core cells W H p q m++sdummy (gpBox W H) a b c d)++filler (gpBox W H+4) (padF cells W H) s
theorem cloud_sep (cells:List Cell) (W H:Nat) (p q:Nat→Pair) (m:Nat→Nat) (a b c d:Bool) (s:Nat→Bool)
    (hC:bounded cells W H) (hs:∀ c∈cells,c.w=1∨c.w= -1):
    ∀ e∈core cells W H p q m++sdummy (gpBox W H) a b c d,∀ f∈filler (gpBox W H+4) (padF cells W H) s,e.x<f.x∧e.y<f.y:=by
  intro e he f hf
  obtain ⟨h1,h2,_⟩:=(filler_props _ _ _).2 f hf
  rcases List.mem_append.mp he with he|he
  · obtain ⟨hx,hy,_⟩:=core_box_sign cells W H p q m hC hs e he; omega
  · obtain ⟨hx,hy⟩:=dummy_upper _ _ _ _ _ e he; omega
theorem cloud_good (cells:List Cell) (W H:Nat) (p q:Nat→Pair) (m:Nat→Nat) (a b c d:Bool) (s:Nat→Bool)
    (hC:bounded cells W H) (hs:∀ c∈cells,c.w=1∨c.w= -1) (hEven:cells.length%2=0)
    (hp:prefixEven cells) (hM:∀ k<probeN W H,m k<256)
    (hChk:fullCap (oldRaw cells)→checkerGrid cells W H) (hP:fullCap (oldRaw cells)→prefixZero cells):
    (total (cloud cells W H p q m a b c d s)=0∧groupScore (cloud cells W H p q m a b c d s)<3)↔
      total (oldRaw cells)=0∧fullCap (oldRaw cells)∧configOK cells W H p q m∧
      (dummyMask a b c d=5∨dummyMask a b c d=10)∧pairZero (filler (gpBox W H+4) (padF cells W H) s):=by
  let f:=filler (gpBox W H+4) (padF cells W H) s
  have hf:=filler_props (gpBox W H+4) (padF cells W H) s
  have hB:=core_box_sign cells W H p q m hC hs
  have hE:(core cells W H p q m).length%2=0:=by rw [core_len]; omega
  have hFE:f.length%2=0:=by change (filler _ _ _).length%2=0; rw [hf.1]; unfold padF; omega
  have hFL:(core cells W H p q m).length+4<f.length:=by change _<(filler _ _ _).length; rw [core_len,hf.1]; unfold padF; omega
  unfold cloud
  rw [padded_dummy_good (core cells W H p q m) f _ _ _ _ _ (fun e he=>(hB e he).2.2) hE
    (fun e he=>⟨(hB e he).1,(hB e he).2.1⟩) (cloud_sep _ _ _ _ _ _ _ _ _ _ _ hC hs)
    (filler_anti _ _ _) (fun e he=>(hf.2 e he).2.2) hFE hFL]
  rw [←and_assoc,←and_assoc,core_cap_equiv cells W H p q m hC hp hM hChk hP]
  simp only [and_assoc,f]
theorem cloud_observed (cells:List Cell) (W H:Nat) (p q:Nat→Pair) (m:Nat→Nat) (s:Nat→Bool)
    (hC:bounded cells W H) (hs:∀ c∈cells,c.w=1∨c.w= -1) (hEven:cells.length%2=0)
    (hp:prefixEven cells) (hM:∀ k<probeN W H,m k<256)
    (hChk:fullCap (oldRaw cells)→checkerGrid cells W H) (hP:fullCap (oldRaw cells)→prefixZero cells)
    (hT:total (oldRaw cells)=0) (hF:fullCap (oldRaw cells)) (hOK:configOK cells W H p q m)
    (hPair:pairZero (filler (gpBox W H+4) (padF cells W H) s)):
    total (cloud cells W H p q m false false true true s)=0∧groupScore (cloud cells W H p q m false false true true s)=3:=by
  let f:=filler (gpBox W H+4) (padF cells W H) s
  have hf:=filler_props (gpBox W H+4) (padF cells W H) s
  have hB:=core_box_sign cells W H p q m hC hs
  have hFE:f.length%2=0:=by change (filler _ _ _).length%2=0; rw [hf.1]; unfold padF; omega
  have hFL:0<f.length:=by change 0<(filler _ _ _).length; rw [hf.1]; unfold padF; omega
  obtain ⟨ht,hc⟩:=(core_cap_equiv cells W H p q m hC hp hM hChk hP).mpr ⟨hT,hF,hOK⟩
  exact padded_dummy_observed (core cells W H p q m) f _ ht hc (fun e he=>⟨(hB e he).1,(hB e he).2.1⟩)
    (cloud_sep _ _ _ _ _ _ _ _ _ _ _ hC hs) (filler_anti _ _ _) (fun e he=>(hf.2 e he).2.2) hFE hFL hPair
#print axioms cloud_good
#print axioms cloud_observed
end GP2

namespace GP2Grid
open ParityKS StrictGuard2 GP2
def cells (P:Nat→Nat→Bool) (A:Grid) (X Y:Nat):List Cell:=(points P X Y).map (fun p=>⟨p.1,p.2,A p.1 p.2⟩)
theorem cells_props (P:Nat→Nat→Bool) (A:Grid) (X Y:Nat) (hs:signedCell P A):
    bounded (cells P A X Y) X Y∧(cells P A X Y).length=(points P X Y).length∧
    (∀ e∈cells P A X Y,e.w=1∨e.w= -1):=by
  refine ⟨?_,by simp [cells],?_⟩
  · intro c hc
    obtain ⟨p,hp,rfl⟩:=List.mem_map.mp hc
    exact ⟨((points_mem P X Y p).mp hp).1,((points_mem P X Y p).mp hp).2.1⟩
  · intro c hc
    obtain ⟨p,hp,rfl⟩:=List.mem_map.mp hc
    have h:=hs p.1 p.2
    have ho:=((points_mem P X Y p).mp hp).2.2
    simpa [ho] using h
theorem cells_filter (P:Nat→Nat→Bool) (A:Grid) (X Y:Nat) (p:StrictGuard2.Event→Bool) (q:PairPad.Event→Bool)
    (h:∀ z∈points P X Y,p (raw ⟨z.1,z.2,A z.1 z.2⟩)=q (ParityBridge.toEvent A z)):
    fs (oldRaw (cells P A X Y)) p=PairPad.filt (ParityBridge.events P A X Y) q:=by
  unfold fs oldRaw cells PairPad.filt PairPad.total ParityBridge.events
  rw [List.map_map,List.filter_map,List.filter_map,List.map_map,List.map_map]
  rw [List.filter_congr (by intro z hz; exact h z hz)]
  rfl
theorem cells_halfQuad (P:Nat→Nat→Bool) (A:Grid) (X Y:Nat) (a b:Int) (L B:Bool):
    halfQuad (oldRaw (cells P A X Y)) a b L B=PairPad.quadrant (ParityBridge.events P A X Y) a b L B:=by
  unfold halfQuad PairPad.quadrant
  exact cells_filter _ _ _ _ _ _ (by intros; rfl)
theorem cells_total (P:Nat→Nat→Bool) (A:Grid) (X Y:Nat):
    total (oldRaw (cells P A X Y))=PairPad.total (ParityBridge.events P A X Y):=by
  simp [total,oldRaw,cells,raw,PairPad.total,ParityBridge.events,ParityBridge.toEvent,List.map_map,Function.comp_def]
theorem cells_fullCap (P:Nat→Nat→Bool) (A:Grid) (X Y:Nat) (hb:outerZero P X Y) (hs:signedCell P A):
    fullCap (oldRaw (cells P A X Y))↔capOne (prefGrid A):=by
  rw [←ParityBridge.fullCap_bridge P A X Y hb hs]
  constructor
  · intro h a b L B
    rw [←cells_halfQuad]
    exact h _ _ _ _
  · intro h a b L B
    rw [cells_halfQuad]
    exact h _ _ _ _
theorem cells_pref (P:Nat→Nat→Bool) (A:Grid) (X Y:Nat) (a:Int):
    fs (oldRaw (cells P A X Y)) (fun e=>decide (e.x<a)==true)=PairPad.xpref (ParityBridge.events P A X Y) a:=by
  unfold PairPad.xpref
  apply cells_filter
  intro z hz; simp [raw,ParityBridge.toEvent] <;> rfl
theorem prefix_complement (l:List Event) (a:Int):
    fs l (fun e=>decide (e.x<a)==true)+fs l (fun e=>decide (e.x<a)==false)=total l:=by
  induction l with
  | nil=>rfl
  | cons e l ih=>
    rw [fs_cons,fs_cons,total_cons]
    simp at ih
    by_cases h:e.x<a <;> simp [h] <;> omega
theorem cells_prefixEven (P:Nat→Nat→Bool) (A:Grid) (X Y:Nat) (hb:outerZero P X Y) (hs:signedCell P A):
    prefixEven (cells P A X Y):=by
  have hx:∀ a:Int,fs (oldRaw (cells P A X Y)) (fun e=>decide (e.x<a)==true)%2=0:=by
    intro a; rw [cells_pref]; exact ParityBridge.prefix_div2 _ _ _ _ hb hs _
  have ht:total (oldRaw (cells P A X Y))%2=0:=by
    have hh:fs (oldRaw (cells P A X Y)) (fun e=>decide (e.x<(X:Int))==true)=total (oldRaw (cells P A X Y)):=by
      apply fs_all
      intro e he
      obtain ⟨c,hc,rfl⟩:=List.mem_map.mp he
      have h:=(cells_props P A X Y hs).1 c hc
      simp [raw,h.1]
    rw [←hh]; exact hx X
  intro a L; cases L
  · have hh:=prefix_complement (oldRaw (cells P A X Y)) a
    have hh':=hx a
    omega
  · exact hx a
theorem cells_full_props (P:Nat→Nat→Bool) (A:Grid) (X Y:Nat) (hb:outerZero P X Y) (hs:signedCell P A)
    (hc:fullCap (oldRaw (cells P A X Y))):
    total (oldRaw (cells P A X Y))=0∧prefixZero (cells P A X Y)∧checkerGrid (cells P A X Y) X Y:=by
  have hCap:capOne (prefGrid A):=(cells_fullCap P A X Y hb hs).mp hc
  have hX:∀ i:Nat,prefGrid A i Y=0:=fun i=>zero_extreme_prefix P A (fun k=>hb k 0 (by simp)) (fun k=>hb 0 k (by simp)) hs hCap i Y (hb i Y (by omega))
  have hY:∀ j:Nat,prefGrid A X j=0:=fun j=>zero_extreme_prefix P A (fun k=>hb k 0 (by simp)) (fun k=>hb 0 k (by simp)) hs hCap X j (hb X j (by omega))
  have hT:total (oldRaw (cells P A X Y))=0:=by rw [cells_total,ParityBridge.total_bridge _ _ _ _ hs,hX]
  have hXnat:∀ a:Nat,PairPad.xpref (ParityBridge.events P A X Y) a=0:=by intro a; rw [ParityBridge.marg_x _ _ _ _ _ hb hs,hX]
  have hYnat:∀ a:Nat,PairPad.ypref (ParityBridge.events P A X Y) a=0:=by intro a; rw [ParityBridge.marg_y _ _ _ _ _ hb hs,hY]
  refine ⟨hT,?_,?_⟩
  · intro a L
    have hLeft:fs (oldRaw (cells P A X Y)) (fun e=>decide (e.x<a)==true)=0:=by
      rw [cells_pref]
      have he:PairPad.xpref (ParityBridge.events P A X Y) a=PairPad.xpref (ParityBridge.events P A X Y) (a.toNat:Int):=by
        apply PairPad.filt_congr
        intro e he
        obtain ⟨p,hp,rfl⟩:=List.mem_map.mp he
        have hh:(ParityBridge.toEvent A p).x<a ↔ (ParityBridge.toEvent A p).x<(a.toNat:Int):=by simp [ParityBridge.toEvent]; omega
        simp [hh]
      rw [he,hXnat]
    cases L
    · have hh:=prefix_complement (oldRaw (cells P A X Y)) a; omega
    · exact hLeft
  · intro i hi j hj L B
    rw [cells_halfQuad,cells_halfQuad,ParityBridge.quad_formula (ParityBridge.events P A X Y) i j L B]
    rw [hXnat,hYnat,ParityBridge.total_bridge _ _ _ _ hs,hX]
    cases L <;> cases B <;> simp [checker]
theorem gridCore_equiv (P:Nat→Nat→Bool) (A:Grid) (X Y:Nat) (hb:outerZero P X Y) (hs:signedCell P A)
    (p q:Nat→Pair) (m:Nat→Nat) (hM:∀ k<probeN X Y,m k<256):
    (total (core (cells P A X Y) X Y p q m)=0∧anchorCap (core (cells P A X Y) X Y p q m))↔
      capOne (prefGrid A)∧configOK (cells P A X Y) X Y p q m:=by
  have hC:=(cells_props P A X Y hs).1
  have hE:=cells_prefixEven P A X Y hb hs
  have hF:=cells_fullCap P A X Y hb hs
  have hPr:=cells_full_props P A X Y hb hs
  rw [core_cap_equiv _ _ _ _ _ _ hC hE hM (fun h=>(hPr h).2.2) (fun h=>(hPr h).2.1)]
  constructor
  · rintro ⟨_,hf,h⟩; exact ⟨hF.mp hf,h⟩
  · rintro ⟨hf,h⟩; exact ⟨(hPr (hF.mpr hf)).1,hF.mpr hf,h⟩
#print axioms cells_prefixEven
#print axioms cells_full_props
#print axioms gridCore_equiv
end GP2Grid

namespace GP2Grid
open GP2 StrictGuard2 ParityKS
theorem cell_even (P:Nat→Nat→Bool) (A:Grid) (X Y:Nat) (hb:outerZero P X Y) (hs:signedCell P A):
    (cells P A X Y).length%2=0:=by
  have hp:=cells_prefixEven P A X Y hb hs X true
  have h:fs (oldRaw (cells P A X Y)) (fun e=>decide (e.x<(X:Int))==true)=total (oldRaw (cells P A X Y)):=by
    apply fs_all
    intro e he
    obtain ⟨c,hc,rfl⟩:=List.mem_map.mp he
    have h:=(cells_props P A X Y hs).1 c hc
    simp [raw,h.1]
  rw [h] at hp
  have hSigns:∀ e∈oldRaw (cells P A X Y),e.w=1∨e.w= -1:=by
    intro e he
    obtain ⟨c,hc,rfl⟩:=List.mem_map.mp he
    exact (cells_props P A X Y hs).2.2 c hc
  have hpar:=total_bounds_parity (oldRaw (cells P A X Y)) hSigns
  simp [oldRaw] at hp hpar
  omega
def gridCloud (P:Nat→Nat→Bool) (A:Grid) (X Y:Nat) (p q:Nat→Pair) (m:Nat→Nat) (a b c d:Bool) (s:Nat→Bool):List Event:=
  cloud (cells P A X Y) X Y p q m a b c d s
theorem gridCloud_good (P:Nat→Nat→Bool) (A:Grid) (X Y:Nat) (hb:outerZero P X Y) (hs:signedCell P A)
    (p q:Nat→Pair) (m:Nat→Nat) (a b c d:Bool) (s:Nat→Bool) (hm:∀ k<probeN X Y,m k<256):
    (total (gridCloud P A X Y p q m a b c d s)=0∧groupScore (gridCloud P A X Y p q m a b c d s)<3)↔
      capOne (prefGrid A)∧configOK (cells P A X Y) X Y p q m∧(dummyMask a b c d=5∨dummyMask a b c d=10)∧
      pairZero (filler (gpBox X Y+4) (padF (cells P A X Y) X Y) s):=by
  obtain ⟨hC,_,hS⟩:=cells_props P A X Y hs
  have hF:=cells_fullCap P A X Y hb hs
  have hP:=cells_full_props P A X Y hb hs
  unfold gridCloud
  rw [cloud_good _ _ _ _ _ _ _ _ _ _ _ hC hS (cell_even P A X Y hb hs) (cells_prefixEven P A X Y hb hs) hm (fun h=>(hP h).2.2) (fun h=>(hP h).2.1)]
  constructor
  · rintro ⟨_,hf,h⟩; exact ⟨hF.mp hf,h⟩
  · rintro ⟨hf,h⟩; exact ⟨(hP (hF.mpr hf)).1,hF.mpr hf,h⟩
theorem gridCloud_obs (P:Nat→Nat→Bool) (A:Grid) (X Y:Nat) (hb:outerZero P X Y) (hs:signedCell P A)
    (p q:Nat→Pair) (m:Nat→Nat) (s:Nat→Bool) (hm:∀ k<probeN X Y,m k<256)
    (hcap:capOne (prefGrid A)) (hOK:configOK (cells P A X Y) X Y p q m)
    (hPair:pairZero (filler (gpBox X Y+4) (padF (cells P A X Y) X Y) s)):
    total (gridCloud P A X Y p q m false false true true s)=0∧groupScore (gridCloud P A X Y p q m false false true true s)=3:=by
  obtain ⟨hC,_,hS⟩:=cells_props P A X Y hs
  have hf:=(cells_fullCap P A X Y hb hs).mpr hcap
  have hP:=cells_full_props P A X Y hb hs
  exact cloud_observed _ _ _ _ _ _ _ hC hS (cell_even P A X Y hb hs) (cells_prefixEven P A X Y hb hs) hm (fun h=>(hP h).2.2) (fun h=>(hP h).2.1) (hP hf).1 hf hOK hPair
#print axioms gridCloud_good
#print axioms gridCloud_obs
end GP2Grid

namespace GP2
open StrictGuard2
def axes (a b:Event):Prop:=a.x≠b.x∧a.y≠b.y
def distinct (l:List Event):Prop:=l.Pairwise axes
theorem apart_axes (a b:List Event) (h:apart a b):∀ e∈a,∀ f∈b,axes e f:=by
  intro e he f hf
  constructor
  · rcases h.1 with hx|hx <;> have hh:=hx e he f hf <;> omega
  · rcases h.2 with hy|hy <;> have hh:=hy e he f hf <;> omega
theorem sep_axes (a b:List Event) (h:separatedPoints a b):∀ e∈a,∀ f∈b,axes e f:=by
  intro e he f hf
  obtain ⟨hx,hy⟩:=h e he
  constructor
  · rcases hx with hx|hx <;> have hh:=hx f hf <;> omega
  · rcases hy with hy|hy <;> have hh:=hy f hf <;> omega
theorem probeY8_inj : ∀ i j:Fin 8,i≠j→(probeY8[i.val]?).getD 0≠(probeY8[j.val]?).getD 0:=by decide
theorem probe8_distinct (m:Nat):distinct (probe8 m):=by
  unfold distinct probe8
  rw [List.pairwise_map]
  apply List.Pairwise.imp_of_mem _ List.pairwise_lt_range
  intro a b ha hb h
  have hA:=List.mem_range.mp ha
  have hB:=List.mem_range.mp hb
  have hh:=probeY8_inj ⟨a,hA⟩ ⟨b,hB⟩ (by intro h'; have hh:=congrArg Fin.val h'; change a=b at hh; omega)
  change (probeY8[a]?).getD 0≠(probeY8[b]?).getD 0 at hh
  change (a:Int)≠b∧((probeY8[a]?).getD 0:Int)≠(probeY8[b]?).getD 0
  omega
theorem translate_distinct (l:List Event) (x y:Int) (h:distinct l):distinct (translate l x y):=by
  unfold distinct translate
  rw [List.pairwise_map]
  apply h.imp
  intro a b hh
  change a.x+x≠b.x+x∧a.y+y≠b.y+y
  exact ⟨by have h:=hh.1; omega,by have h:=hh.2; omega⟩
theorem blockAt_distinct (W H:Nat) (p q:Nat→Pair) (m:Nat→Nat) (t:Nat):distinct (blockAt W H p q m t):=by
  unfold blockAt
  split
  · unfold gpGuard distinct axes; simp; omega
  · split
    · exact translate_distinct _ _ _ (probe8_distinct _)
    · unfold gpGuard distinct axes; simp; omega
theorem core_distinct (cells:List Cell) (W H:Nat) (p q:Nat→Pair) (m:Nat→Nat)
    (hc:bounded cells W H) (hcd:cells.Pairwise (fun a b=>a.i≠b.i∨a.j≠b.j)):
    distinct (core cells W H p q m):=by
  unfold distinct core
  rw [List.pairwise_append,List.pairwise_flatten]
  refine ⟨?_,⟨?_,?_⟩,?_⟩
  · unfold oldJitter; rw [List.pairwise_map]
    apply hcd.imp_of_mem
    intro a b ha hb h; exact jitter_axes W H a b (hc a ha) (hc b hb) h
  · intro b hb; obtain ⟨t,ht,rfl⟩:=List.mem_map.mp hb; exact blockAt_distinct _ _ _ _ _ _
  · apply (roster_pairwise _ _ _ _ _).imp
    intro a b h; exact apart_axes a b h
  · intro e he f hf
    obtain ⟨b,hb,hf⟩:=List.mem_flatten.mp hf
    obtain ⟨t,ht,rfl⟩:=List.mem_map.mp hb
    exact sep_axes _ _ (old_separated_block cells W H p q m t (List.mem_range.mp ht) hc) e he f hf
theorem filler_distinct (box:Int) (F:Nat) (s:Nat→Bool):distinct (filler box F s):=by
  apply (filler_anti box F s).imp
  intro a b h
  exact ⟨by have hh:=h.1; omega,by have hh:=h.2; omega⟩
theorem dummy_distinct (a b c d:Bool):distinct (dummy a b c d):=by
  unfold distinct dummy axes; simp
theorem sdummy_distinct (t:Int) (a b c d:Bool):distinct (sdummy t a b c d):=by
  unfold sdummy shift distinct
  rw [List.pairwise_map]
  apply (dummy_distinct a b c d).imp
  intro e f h
  change e.x+t≠f.x+t∧e.y+t≠f.y+t
  exact ⟨by have hh:=h.1; omega,by have hh:=h.2; omega⟩
theorem cloud_distinct (cells:List Cell) (W H:Nat) (p q:Nat→Pair) (m:Nat→Nat) (a b c d:Bool) (s:Nat→Bool)
    (hC:bounded cells W H) (hcd:cells.Pairwise (fun a b=>a.i≠b.i∨a.j≠b.j)) (hs:∀ c∈cells,c.w=1∨c.w= -1):
    distinct (cloud cells W H p q m a b c d s):=by
  unfold cloud distinct
  rw [List.pairwise_append,List.pairwise_append]
  refine ⟨⟨core_distinct _ _ _ _ _ _ hC hcd,sdummy_distinct _ _ _ _ _,?_⟩,filler_distinct _ _ _,?_⟩
  · intro e he f hf
    obtain ⟨h1,h2,_⟩:=core_box_sign cells W H p q m hC hs e he
    obtain ⟨h3,h4,_⟩:=(sdummy_props _ _ _ _ _).2 f hf
    exact ⟨by omega,by omega⟩
  · intro e he f hf
    obtain ⟨hx,hy⟩:=cloud_sep cells W H p q m a b c d s hC hs e he f hf
    exact ⟨by omega,by omega⟩
#print axioms core_distinct
#print axioms cloud_distinct
end GP2

namespace StrictPopulation
open ParityKS
open PairPad (Pair allPairs allBalanced pairs flattenBits allPairs_nodup allPairs_length allPairs_complete flattenBits_length flattenBits_inj flattenBits_surj allBalanced_count list_flatMap_const_length)
def prodList (a:List α) (b:List β):List (α×β):=a.flatMap (fun x=>b.map (fun y=>(x,y)))
theorem prod_mem (a:List α) (b:List β) (q:α×β):q∈prodList a b↔q.1∈a∧q.2∈b:=by
  obtain ⟨x,y⟩:=q
  simp [prodList,List.mem_flatMap,List.mem_map]
theorem prod_len (a:List α) (b:List β):(prodList a b).length=a.length*b.length:=by
  induction a with
  | nil=>simp [prodList]
  | cons x a ih=>simp [prodList,Nat.add_mul] at *; omega
theorem prod_nodup (a:List α) (b:List β) (ha:a.Nodup) (hb:b.Nodup):(prodList a b).Nodup:=by
  change List.Pairwise (fun x y=>x≠y) _
  unfold prodList
  rw [List.pairwise_flatMap]
  refine ⟨?_,?_⟩
  · intro x hx
    rw [List.pairwise_map]
    exact hb.imp (fun h e=>h (congrArg Prod.snd e))
  · apply ha.imp
    intro x y h s hs t ht he
    obtain ⟨p,hp,rfl⟩:=List.mem_map.mp hs
    obtain ⟨q,hq,rfl⟩:=List.mem_map.mp ht
    exact h (congrArg Prod.fst he)
theorem pair_mem_all (q:List Pair) (n:Nat):q∈allPairs n↔q.length=n:=by
  constructor
  · exact allPairs_length n q
  · intro h; rw [←h]; exact allPairs_complete q
theorem opp_pair (p:Pair):PairPad.pairW p=0↔p.1≠p.2:=by obtain ⟨a,b⟩:=p; cases a <;> cases b <;> decide
theorem balanced_mem (n:Nat) (q:List Pair):q∈allBalanced n↔q.length=n∧∀ p∈q,p.1≠p.2:=by
  induction n generalizing q with
  | zero=>cases q <;> simp [allBalanced]
  | succ n ih=>
    cases q with
    | nil=>simp [allBalanced]
    | cons p q=>
      have hp:p∈pairs:=by obtain ⟨a,b⟩:=p; cases a <;> cases b <;> decide
      simp only [allBalanced,List.mem_flatMap,List.mem_map,List.mem_filter,beq_iff_eq,ih]
      constructor
      · rintro ⟨a,⟨ha,h0⟩,b,⟨hb,hopp⟩,he⟩
        obtain ⟨rfl,rfl⟩:=List.cons.inj he
        exact ⟨by simp [hb],by intro x hx; rcases List.mem_cons.mp hx with rfl|hx; exact (opp_pair _).mp h0; exact hopp x hx⟩
      · rintro ⟨hlen,hopp⟩
        refine ⟨p,⟨hp,(opp_pair p).mpr (hopp p (by simp))⟩,q,⟨by simp at hlen; omega,?_⟩,rfl⟩
        intro x hx; exact hopp x (by simp [hx])
theorem balanced_nodup (n:Nat):(allBalanced n).Nodup:=by
  induction n with
  | zero=>simp [allBalanced]
  | succ n ih=>
    change List.Pairwise (fun a b=>a≠b) _
    unfold allBalanced
    rw [List.pairwise_flatMap]
    refine ⟨?_,?_⟩
    · intro a ha; rw [List.pairwise_map]; exact ih.imp (fun h he=>h (List.cons.inj he).2)
    · have h:pairs.Nodup:=by decide
      apply (h.filter _).imp
      intro a b hab x hx y hy he
      obtain ⟨s,hs,rfl⟩:=List.mem_map.mp hx
      obtain ⟨t,ht,rfl⟩:=List.mem_map.mp hy
      exact hab (List.cons.inj he).1
abbrev Cfg := List Bool × List Pair × List Bool × List Pair
def cfgs (m p f:Nat):List Cfg:=prodList (allStates m) (prodList (allPairs p) (prodList (allStates 4) (allPairs f)))
def cfgBits (q:Cfg):List Bool:=q.1++flattenBits q.2.1++q.2.2.1++flattenBits q.2.2.2
def totalN (m p f:Nat):Nat:=m+2*p+4+2*f
theorem cfg_mem (m p f:Nat) (q:Cfg):q∈cfgs m p f↔q.1.length=m∧q.2.1.length=p∧q.2.2.1.length=4∧q.2.2.2.length=f:=by
  simp [cfgs,prod_mem,allStates_mem,pair_mem_all]
theorem cfg_nodup (m p f:Nat):(cfgs m p f).Nodup:=prod_nodup _ _ (allStates_nodup _) (prod_nodup _ _ (allPairs_nodup _) (prod_nodup _ _ (allStates_nodup _) (allPairs_nodup _)))
theorem cfg_len (m p f:Nat) (q:Cfg) (h:q∈cfgs m p f):(cfgBits q).length=totalN m p f:=by
  obtain ⟨h1,h2,h3,h4⟩:=(cfg_mem _ _ _ _).mp h
  simp [cfgBits,totalN,flattenBits_length,h1,h2,h3,h4,Nat.add_assoc]
theorem cfg_bits_inj (m p f:Nat) (q r:Cfg) (hq:q∈cfgs m p f) (hr:r∈cfgs m p f) (h:cfgBits q=cfgBits r):q=r:=by
  obtain ⟨a,b,c,d⟩:=q
  obtain ⟨e,g,j,k⟩:=r
  obtain ⟨h1,h2,h3,h4⟩:=(cfg_mem _ _ _ _).mp hq
  obtain ⟨h5,h6,h7,h8⟩:=(cfg_mem _ _ _ _).mp hr
  simp at h1 h2 h3 h4 h5 h6 h7 h8
  change a++flattenBits b++c++flattenBits d=e++flattenBits g++j++flattenBits k at h
  obtain ⟨hL,hR⟩:=List.append_inj h (by simp [flattenBits_length,h1,h2,h3,h5,h6,h7])
  obtain ⟨hL',hC⟩:=List.append_inj hL (by simp [flattenBits_length,h1,h2,h5,h6])
  obtain ⟨hA,hB⟩:=List.append_inj hL' (by simp [h1,h5])
  simp [hA,flattenBits_inj _ _ hB,hC,flattenBits_inj _ _ hR]
theorem cfg_bits_surj (m p f:Nat) (b:List Bool) (h:b.length=totalN m p f):
    ∃ q∈cfgs m p f,cfgBits q=b:=by
  let a:=b.take m
  let b1:=b.drop m
  let b2:=b1.take (2*p)
  let b3:=b1.drop (2*p)
  let c:=b3.take 4
  let d:=b3.drop 4
  have ha:a.length=m:=by simp [a,h,totalN]; omega
  have hb:b2.length=2*p:=by simp [b2,b1,h,totalN]; omega
  have hc:c.length=4:=by simp [c,b3,b1,h,totalN]; omega
  have hd:d.length=2*f:=by simp [d,b3,b1,h,totalN]; omega
  obtain ⟨t,ht,he⟩:=flattenBits_surj p b2 hb
  obtain ⟨u,hu,hj⟩:=flattenBits_surj f d hd
  refine ⟨(a,t,c,u),(cfg_mem _ _ _ _).mpr ⟨ha,ht,hc,hu⟩,?_⟩
  simp only [cfgBits,he,hj]
  have h1:=List.take_append_drop 4 b3
  have h2:=List.take_append_drop (2*p) b1
  have h3:=List.take_append_drop m b
  change a++b2++c++d=b
  rw [List.append_assoc,List.append_assoc,show c++d=b3 from h1,show b2++b3=b1 from h2,show a++b1=b from h3]
theorem cfg_perm (m p f:Nat):((cfgs m p f).map cfgBits).Perm (allStates (totalN m p f)):=by
  have hn:((cfgs m p f).map cfgBits).Nodup:=by
    change List.Pairwise (fun a b=>a≠b) _
    rw [List.pairwise_map]
    apply (cfg_nodup m p f).imp_of_mem
    intro a b ha hb hn he
    exact hn (cfg_bits_inj m p f a b ha hb he)
  rw [List.perm_iff_count]
  intro b
  rw [hn.count,(allStates_nodup _).count]
  have h:b∈(cfgs m p f).map cfgBits↔b∈allStates (totalN m p f):=by
    constructor
    · intro h; obtain ⟨q,hq,rfl⟩:=List.mem_map.mp h; exact (allStates_mem _ _).mpr (cfg_len _ _ _ _ hq)
    · intro h; obtain ⟨q,hq,he⟩:=cfg_bits_surj _ _ _ _ ((allStates_mem _ _).mp h); exact List.mem_map.mpr ⟨q,hq,he⟩
  simp [h]
def balancedCfgs (m p f:Nat):List Cfg:=(cfgs m p f).filter (fun q=>(cfgBits q).count true==totalN m p f/2)
theorem balancedCfgs_count (m p f:Nat):(balancedCfgs m p f).length=pascalChoose (totalN m p f) (totalN m p f/2):=by
  have h:=((cfg_perm m p f).filter (fun b=>b.count true==totalN m p f/2)).length_eq
  rw [List.filter_map,List.length_map] at h
  change (balancedCfgs m p f).length=(fixedLabels (totalN m p f) (totalN m p f/2)).length at h
  rwa [fixedLabels_count] at h
#print axioms balanced_mem
#print axioms cfg_perm
#print axioms balancedCfgs_count
end StrictPopulation

namespace StrictPopulation
open ParityKS
open PairPad (Pair allPairs allBalanced flattenBits flattenBits_count balanced_positive allBalanced_count)
def dummyGood : List (List Bool):=[[true,false,true,false],[false,true,false,true]]
theorem dummyGood_props (d:List Bool) (h:d∈dummyGood):d.length=4∧d.count true=2:=by
  simp [dummyGood] at h
  rcases h with rfl|rfl <;> decide
theorem balanced_bits_count (q:List Pair) (n:Nat) (h:q∈allBalanced n):(flattenBits q).count true=n:=by
  obtain ⟨hlen,hopp⟩:=(balanced_mem n q).mp h
  rw [flattenBits_count,balanced_positive _ ?_,hlen]
  rw [List.all_eq_true]
  intro a ha
  simp [PairPad.isBalanced,(opp_pair a).mpr (hopp a ha)]
noncomputable def goodCfgs (P:Nat→Nat→Bool) (X Y p f:Nat):List Cfg:=prodList (goodMasks P X Y) (prodList (allBalanced p) (prodList dummyGood (allBalanced f)))
theorem goodCfgs_mem (P:Nat→Nat→Bool) (X Y p f:Nat) (q:Cfg):
    q∈goodCfgs P X Y p f↔q.1∈goodMasks P X Y∧q.2.1∈allBalanced p∧q.2.2.1∈dummyGood∧q.2.2.2∈allBalanced f:=by
  simp [goodCfgs,prod_mem]
theorem goodCfgs_count (P:Nat→Nat→Bool) (X Y p f:Nat):(goodCfgs P X Y p f).length=(goodMasks P X Y).length*2^p*2*2^f:=by
  simp [goodCfgs,prod_len,allBalanced_count,dummyGood,Nat.mul_assoc]
theorem goodCfgs_nodup (P:Nat→Nat→Bool) (X Y p f:Nat):(goodCfgs P X Y p f).Nodup:=
  prod_nodup _ _ (goodMasks_nodup _ _ _) (prod_nodup _ _ (balanced_nodup _) (prod_nodup _ _ (by decide) (balanced_nodup _)))
theorem goodCfgs_balanced (P:Nat→Nat→Bool) (X Y p f:Nat) (hb:outerZero P X Y) (q:Cfg)
    (h:q∈goodCfgs P X Y p f):
    q∈balancedCfgs (points P X Y).length p f:=by
  obtain ⟨ha,hp,hd,hf⟩:=(goodCfgs_mem _ _ _ _ _ _).mp h
  have ha':=(goodMasks_mem _ _ _ _).mp ha
  have hpc:=(balanced_mem p q.2.1).mp hp
  have hfc:=(balanced_mem f q.2.2.2).mp hf
  have hd':=dummyGood_props _ hd
  have hcount:=goodMasks_balanced P X Y hb q.1 ha
  have hpc':=balanced_bits_count _ _ hp
  have hfc':=balanced_bits_count _ _ hf
  simp only [balancedCfgs,List.mem_filter,beq_iff_eq]
  refine ⟨(cfg_mem _ _ _ _).mpr ⟨ha'.1,hpc.1,hd'.1,hfc.1⟩,?_⟩
  simp [cfgBits,totalN,List.count_append,hpc',hfc',hd'.2]
  omega
#print axioms goodCfgs_count
#print axioms goodCfgs_balanced
end StrictPopulation

namespace StrictPopulation
def access (l:List α) (d:α) (i:Nat):α:=l[i]?.getD d
theorem access_range (l:List α) (d:α):(List.range l.length).map (access l d)=l:=by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp [access,List.getElem?_eq_getElem hj]
theorem map_range_split (f:Nat→α) (m n:Nat):
    (List.range (m+n)).map f=(List.range m).map f++(List.range n).map (fun i=>f (m+i)):=by
  rw [List.range_add,List.map_append,List.map_map]
  rfl
def getPair (q:List PairPad.Pair) (i:Nat):PairPad.Pair:=access q (false,false) i
def getBit (q:List Bool) (i:Nat):Bool:=access q false i
theorem pair_access_iff (q:List PairPad.Pair) (n:Nat) (hlen:q.length=n):
    (∀ k<n,(getPair q k).1≠(getPair q k).2)↔∀ p∈q,p.1≠p.2:=by
  rw [←hlen]
  constructor
  · intro h p hp
    obtain ⟨k,hk,rfl⟩:=List.mem_iff_getElem.mp hp
    simpa [getPair,access,List.getElem?_eq_getElem hk] using h k hk
  · intro h k hk
    have hh:=h q[k] (List.mem_iff_getElem.mpr ⟨k,hk,rfl⟩)
    simpa [getPair,access,List.getElem?_eq_getElem hk] using hh
theorem dummy_access (l:List Bool) (h:l.length=4):
    (getBit l 0).toNat+2*(getBit l 1).toNat+4*(getBit l 2).toNat+8*(getBit l 3).toNat=5∨
    (getBit l 0).toNat+2*(getBit l 1).toNat+4*(getBit l 2).toNat+8*(getBit l 3).toNat=10↔l∈dummyGood:=by
  match l with
  | [a,b,c,d]=>cases a <;> cases b <;> cases c <;> cases d <;> decide
  | []=>simp at h
  | [_]=>simp at h
  | [_,_]=>simp at h
  | [_,_,_]=>simp at h
  | _::_::_::_::_::_=>simp at h
#print axioms pair_access_iff
#print axioms dummy_access
end StrictPopulation
namespace StrictPopulation
open StrictGuard2 ParityKS
def bits (l:List StrictGuard2.Event):List Bool:=l.map (fun e=>decide (e.w=1))
theorem bit_of_sign (b:Bool):decide (sign b=1)=b:=by cases b <;> decide
theorem bits_total (l:List StrictGuard2.Event) (hs:∀ e∈l,e.w=1∨e.w= -1):
    StrictGuard2.total l=2*((bits l).count true:Int)-l.length:=by
  induction l with
  | nil=>rfl
  | cons e l ih=>
    have hh:=ih (fun a ha=>hs a (by simp [ha]))
    have he:=hs e (by simp)
    rcases he with he|he <;> simp [bits,total_cons,he] at * <;> omega
theorem filler_bits (box:Int) (l:List Bool):
    bits (filler box l.length (getBit l))=l:=by
  unfold bits filler
  simp only [List.map_map,Function.comp_def,bit_of_sign]
  exact access_range l false
theorem filler_sign_pairZero (l:List StrictGuard2.Event) (q:List PairPad.Pair)
    (hs:∀ e∈l,e.w=1∨e.w= -1) (hb:bits l=PairPad.flattenBits q):
    pairZero l↔∀ p∈q,p.1≠p.2:=by
  induction q generalizing l with
  | nil=>
    have hh:=congrArg List.length hb
    simp [bits,PairPad.flattenBits] at hh
    simp [hh,pairZero]
  | cons p q ih=>
    obtain ⟨a,b⟩:=p
    cases l with
    | nil=>simp [bits,PairPad.flattenBits,PairPad.pairBits] at hb
    | cons e l=>
      cases l with
      | nil=>simp [bits,PairPad.flattenBits,PairPad.pairBits] at hb
      | cons f l=>
        have hE:=hs e (by simp)
        have hF:=hs f (by simp)
        have hl:∀ e∈l,e.w=1∨e.w= -1:=by intro z hz; exact hs z (by simp [hz])
        change decide (e.w=1)::decide (f.w=1)::bits l=a::b::PairPad.flattenBits q at hb
        have h1:decide (e.w=1)=a:=(List.cons.inj hb).1
        have h2:decide (f.w=1)=b:=(List.cons.inj (List.cons.inj hb).2).1
        have h3:bits l=PairPad.flattenBits q:=(List.cons.inj (List.cons.inj hb).2).2
        have hh:e.w+f.w=0↔a≠b:=by rw [←h1,←h2]; rcases hE with hE|hE <;> rcases hF with hF|hF <;> simp [hE,hF]
        simp only [pairZero,hh,ih l hl h3,List.mem_cons]
        constructor
        · rintro ⟨h,hq⟩ p (rfl|hp)
          · exact h
          · exact hq p hp
        · intro h; exact ⟨h (a,b) (Or.inl rfl),fun p hp=>h p (Or.inr hp)⟩
theorem dummy_bits (t:Int) (l:List Bool) (h:l.length=4):
    bits (sdummy t (getBit l 0) (getBit l 1) (getBit l 2) (getBit l 3))=l:=by
  match l with
  | [a,b,c,d]=>cases a <;> cases b <;> cases c <;> cases d <;> rfl
  | []=>simp at h
  | [_]=>simp at h
  | [_,_]=>simp at h
  | [_,_,_]=>simp at h
  | _::_::_::_::_::_=>simp at h
end StrictPopulation

namespace GP2Pop
open PairPad (Pair allPairs allPairs_complete allPairs_length allPairs_nodup flattenBits flattenBits_length flattenBits_inj flattenBits_surj)
open StrictPopulation
def chunkAt (l:List Pair) (k:Nat):List Pair:=(l.drop (6*k)).take 6
def seq (opts:Nat→List (List Pair)):Nat→List (List Pair)
  | 0=>[[]]
  | n+1=>(seq opts n).flatMap (fun a=>(opts n).map (fun b=>a++b))
theorem chunk_append_left (a b:List Pair) (k:Nat) (h:6*k+6≤a.length):
    chunkAt (a++b) k=chunkAt a k:=by
  unfold chunkAt
  rw [List.drop_append_of_le_length (by omega),List.take_append_of_le_length (by simp; omega)]
theorem chunk_append_last (a b:List Pair) (n:Nat) (ha:a.length=6*n) (hb:b.length=6):
    chunkAt (a++b) n=b:=by
  unfold chunkAt
  rw [←ha,List.drop_left,←hb,List.take_length]
theorem seq_mem (opts:Nat→List (List Pair)) (hLen:∀ n,∀ l∈opts n,l.length=6) (n:Nat) (l:List Pair):
    l∈seq opts n↔l.length=6*n∧∀ k<n,chunkAt l k∈opts k:=by
  induction n generalizing l with
  | zero=>cases l <;> simp [seq]
  | succ n ih=>
    constructor
    · intro h
      obtain ⟨a,ha,hh⟩:=List.mem_flatMap.mp h
      obtain ⟨b,hb,rfl⟩:=List.mem_map.mp hh
      obtain ⟨hal,hA⟩:=(ih a).mp ha
      have hbl:=hLen n b hb
      refine ⟨by simp [hal,hbl]; omega,?_⟩
      intro k hk
      by_cases h:k<n
      · rw [chunk_append_left _ _ _ (by omega)]; exact hA k h
      · have hh:k=n:=by omega
        rw [hh,chunk_append_last _ _ _ hal hbl]; exact hb
    · rintro ⟨hl,h⟩
      let a:=l.take (6*n)
      let b:=l.drop (6*n)
      have ha:a.length=6*n:=by simp [a,hl]
      have hb:b.length=6:=by simp [b,hl]; omega
      have he:a++b=l:=List.take_append_drop _ _
      have hA:∀ k<n,chunkAt a k∈opts k:=by
        intro k hk; have hh:=h k (by omega)
        rw [←he,chunk_append_left _ _ _ (by omega)] at hh
        exact hh
      have hB:b∈opts n:=by
        have hh:=h n (by omega)
        rw [←he,chunk_append_last _ _ _ ha hb] at hh; exact hh
      exact List.mem_flatMap.mpr ⟨a,(ih a).mpr ⟨ha,hA⟩,List.mem_map.mpr ⟨b,hB,he⟩⟩
theorem seq_nodup (opts:Nat→List (List Pair)) (hL:∀ n,∀ l∈opts n,l.length=6) (hN:∀ n,(opts n).Nodup) (n:Nat):(seq opts n).Nodup:=by
  induction n with
  | zero=>simp [seq]
  | succ n ih=>
    change List.Pairwise (fun a b=>a≠b) _
    unfold seq
    rw [List.pairwise_flatMap]
    refine ⟨?_,?_⟩
    · intro a ha
      rw [List.pairwise_map]
      exact (hN n).imp (fun h he=>h (List.append_inj he (by rfl)).2)
    · apply ih.imp_of_mem
      intro a b ha hb h x hx y hy he
      obtain ⟨u,hu,rfl⟩:=List.mem_map.mp hx
      obtain ⟨v,hv,rfl⟩:=List.mem_map.mp hy
      have hA: a.length=6*n:=((seq_mem opts hL n a).mp ha).1
      have hB: b.length=6*n:=((seq_mem opts hL n b).mp hb).1
      exact h (List.append_inj he (by omega)).1
theorem seq_count (opts:Nat→List (List Pair)) (h:∀ n,(opts n).length=8) (n:Nat):(seq opts n).length=8^n:=by
  induction n with
  | zero=>rfl
  | succ n ih=>
    unfold seq
    rw [PairPad.list_flatMap_const_length _ _ 8 (by intro a ha; simp [h]),ih,Nat.pow_succ]
#print axioms seq_mem
#print axioms seq_nodup
#print axioms seq_count
end GP2Pop

namespace GP2Pop
open PairPad (Pair allPairs allPairs_complete allPairs_length flattenBits)
open StrictPopulation
def maskPairs (m:Nat):List Pair:=
  [(m.testBit 0,m.testBit 1),(m.testBit 2,m.testBit 3),(m.testBit 4,m.testBit 5),(m.testBit 6,m.testBit 7)]
def maskWord (l:List Bool):Nat:=
  (getBit l 0).toNat+2*(getBit l 1).toNat+4*(getBit l 2).toNat+8*(getBit l 3).toNat+
  16*(getBit l 4).toNat+32*(getBit l 5).toNat+64*(getBit l 6).toNat+128*(getBit l 7).toNat
def maskOf (l:List Pair):Nat:=maskWord (flattenBits l)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem maskPairs_inverse_table : (allPairs 4).all (fun l=>decide (maskOf l<256∧maskPairs (maskOf l)=l))=true:=by decide
theorem maskPairs_inverse (l:List Pair) (h:l.length=4):maskOf l<256∧maskPairs (maskOf l)=l:=by
  have hh:=List.all_eq_true.mp maskPairs_inverse_table l ((pair_mem_all l 4).mpr h)
  exact of_decide_eq_true hh
def leftPair (l:List Pair):Pair:=getPair l 0
def rightPair (l:List Pair):Pair:=getPair l 5
def middlePairs (l:List Pair):List Pair:=(l.drop 1).take 4
def probeMask (l:List Pair):Nat:=maskOf (middlePairs l)
theorem chunk_decode (l:List Pair) (h:l.length=6):
    probeMask l<256∧[leftPair l]++maskPairs (probeMask l)++[rightPair l]=l:=by
  match l with
  | [a,b,c,d,e,f]=>
    have hi:=maskPairs_inverse [b,c,d,e] rfl
    exact ⟨hi.1,by change [a]++maskPairs (maskOf [b,c,d,e])++[f]=_; rw [hi.2]; rfl⟩
  | []=>simp at h
  | [_]=>simp at h
  | [_,_]=>simp at h
  | [_,_,_]=>simp at h
  | [_,_,_,_]=>simp at h
  | [_,_,_,_,_]=>simp at h
  | _::_::_::_::_::_::_::_=>simp at h
def opposite : List Pair:=[(true,false),(false,true)]
theorem opposite_mem (p:Pair):p∈opposite↔p.1≠p.2:=by obtain ⟨a,b⟩:=p; cases a <;> cases b <;> decide
-- matching GP2.masksFor verbatim, separate for a short iteration build
def maskOptions (z:Int):List Nat:=if z= -1 then [149,163] else if z=0 then [106,149] else if z=1 then [92,106] else []
def options (z:Int):List (List Pair):=opposite.flatMap (fun a=>(maskOptions z).flatMap (fun m=>opposite.map (fun b=>[a]++maskPairs m++[b])))
theorem opt_mem (z:Int) (l:List Pair):l∈options z↔
    l.length=6∧(leftPair l).1≠(leftPair l).2∧(rightPair l).1≠(rightPair l).2∧probeMask l∈maskOptions z:=by
  have hm:∀ m∈maskOptions z,maskOf (maskPairs m)=m:=by
    intro m hm
    by_cases hz:z= -1
    · simp [maskOptions,hz] at hm; rcases hm with rfl|rfl <;> decide
    · by_cases hz':z=0
      · simp [maskOptions,hz'] at hm; rcases hm with rfl|rfl <;> decide
      · by_cases hz'':z=1
        · simp [maskOptions,hz''] at hm; rcases hm with rfl|rfl <;> decide
        · simp [maskOptions,hz,hz',hz''] at hm
  constructor
  · intro h
    obtain ⟨a,ha,h⟩:=List.mem_flatMap.mp h
    obtain ⟨m,hm',h⟩:=List.mem_flatMap.mp h
    obtain ⟨b,hb,rfl⟩:=List.mem_map.mp h
    refine ⟨rfl,(opposite_mem a).mp ha,(opposite_mem b).mp hb,?_⟩
    change maskOf (maskPairs m)∈maskOptions z
    rwa [hm m hm']
  · rintro ⟨hl,ha,hb,hm'⟩
    exact List.mem_flatMap.mpr ⟨leftPair l,(opposite_mem _).mpr ha,List.mem_flatMap.mpr ⟨probeMask l,hm',
      List.mem_map.mpr ⟨rightPair l,(opposite_mem _).mpr hb,(chunk_decode l hl).2⟩⟩⟩
theorem options_len (z:Int) (hz:-1≤z∧z≤1):(options z).length=8:=by
  have h:z= -1∨z=0∨z=1:=by omega
  rcases h with rfl|rfl|rfl <;> decide
theorem options_nodup (z:Int):(options z).Nodup:=by
  by_cases h:z= -1∨z=0∨z=1
  · rcases h with rfl|rfl|rfl <;> decide
  · have hz:maskOptions z=[]:=by
      unfold maskOptions
      have h1:z≠ -1:=by omega
      have h2:z≠0:=by omega
      have h3:z≠1:=by omega
      simp [h1,h2,h3]
    simp [options,opposite,hz]
theorem options_fixed_len (z:Int) (l:List Pair) (h:l∈options z):l.length=6:=((opt_mem _ _).mp h).1
#print axioms maskPairs_inverse
#print axioms chunk_decode
#print axioms opt_mem
#print axioms options_nodup
end GP2Pop

namespace GP2Pop
open PairPad (Pair flattenBits flattenBits_count allBalanced allBalanced_count)
open StrictPopulation ParityKS
theorem options_bits_count (z:Int) (l:List Pair) (h:l∈options z):(flattenBits l).count true=6:=by
  obtain ⟨a,ha,h⟩:=List.mem_flatMap.mp h
  obtain ⟨m,hm,h⟩:=List.mem_flatMap.mp h
  obtain ⟨b,hb,rfl⟩:=List.mem_map.mp h
  have hm':m=149∨m=163∨m=106∨m=92:=by
    by_cases hz:z= -1
    · simp [maskOptions,hz] at hm; rcases hm with rfl|rfl <;> simp
    · by_cases hz':z=0
      · simp [maskOptions,hz'] at hm; rcases hm with rfl|rfl <;> simp
      · by_cases hz'':z=1
        · simp [maskOptions,hz''] at hm; rcases hm with rfl|rfl <;> simp
        · simp [maskOptions,hz,hz',hz''] at hm
  simp [opposite] at ha hb
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> rcases hm' with rfl|rfl|rfl|rfl <;> decide
theorem seq_bits_count (z:Nat→Int) (n:Nat) (l:List Pair) (hl:l∈seq (fun k=>options (z k)) n):
    (flattenBits l).count true=6*n:=by
  induction n generalizing l with
  | zero=>simp [seq] at hl; subst l; rfl
  | succ n ih=>
    obtain ⟨a,ha,h⟩:=List.mem_flatMap.mp hl
    obtain ⟨b,hb,rfl⟩:=List.mem_map.mp h
    have h1:=ih a ha
    have h2:=options_bits_count (z n) b hb
    unfold flattenBits at *
    rw [List.flatMap_append,List.count_append,h1,h2]
    omega
theorem seq_good_count (z:Nat→Int) (n:Nat) (hz:∀ k,-1≤z k∧z k≤1):(seq (fun k=>options (z k)) n).length=8^n:=seq_count _ (fun k=>options_len _ (hz k)) n
theorem seq_good_nodup (z:Nat→Int) (n:Nat):(seq (fun k=>options (z k)) n).Nodup:=seq_nodup _ (fun _k _l h=>options_fixed_len _ _ h) (fun _k=>options_nodup _) n
#print axioms seq_bits_count
#print axioms seq_good_count
end GP2Pop

namespace GP2Pop
open PairPad (Pair flattenBits)
theorem chunk_length (l:List Pair) (n k:Nat) (hl:l.length=6*n) (hk:k<n):(chunkAt l k).length=6:=by
  simp [chunkAt,hl]; omega
theorem chunk_flatten (l:List Pair) (n:Nat) (hl:l.length=6*n):
    (List.range n).flatMap (chunkAt l)=l:=by
  induction n generalizing l with
  | zero=>
    have h:l=[]:=by simpa using hl
    simp [h]
  | succ n ih=>
    let a:=l.take (6*n)
    let b:=l.drop (6*n)
    have ha:a.length=6*n:=by simp [a,hl]
    have hb:b.length=6:=by simp [b,hl]; omega
    have hab:a++b=l:=List.take_append_drop _ _
    rw [List.range_succ,List.flatMap_append]
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
    have hEq:(List.range n).flatMap (chunkAt l)=(List.range n).flatMap (chunkAt a):=by
      have hh:∀ k∈List.range n,chunkAt l k=chunkAt a k:=by
        intro k hk
        have hK:=List.mem_range.mp hk
        rw [←hab,chunk_append_left _ _ _ (by omega)]
      generalize List.range n = r at hh ⊢
      induction r with
      | nil=>rfl
      | cons k r ih=>simp only [List.flatMap_cons]; rw [hh k (by simp),ih (by intro j hj; exact hh j (by simp [hj]))]
    rw [hEq,ih a ha,←hab,chunk_append_last _ _ _ ha hb]
theorem chunk_getter (l:List Pair) (n k i:Nat) (_hl:l.length=6*n) (_hk:k<n) (hi:i<6):
    StrictPopulation.getPair (chunkAt l k) i=StrictPopulation.getPair l (6*k+i):=by
  unfold StrictPopulation.getPair StrictPopulation.access chunkAt
  rw [List.getElem?_take,ite_eq_left hi,List.getElem?_drop]
#print axioms chunk_flatten
#print axioms chunk_getter
end GP2Pop

namespace GP2Pop
open GP2 StrictGuard2
open PairPad (flattenBits pairBits)
open StrictPopulation (bits bit_of_sign)
def leftAt (l:List PairPad.Pair) (k:Nat):PairPad.Pair:=leftPair (chunkAt l k)
def rightAt (l:List PairPad.Pair) (k:Nat):PairPad.Pair:=rightPair (chunkAt l k)
def maskAt (l:List PairPad.Pair) (k:Nat):Nat:=probeMask (chunkAt l k)
theorem maskAt_bound (l:List PairPad.Pair) (n k:Nat) (hl:l.length=6*n) (hk:k<n):maskAt l k<256:=(chunk_decode _ (chunk_length _ _ _ hl hk)).1
theorem bits_translate (l:List Event) (x y:Int):bits (translate l x y)=bits l:=by simp [bits,translate,List.map_map,Function.comp_def]
theorem bits_probe (m:Nat):bits (probe8 m)=flattenBits (maskPairs m):=by
  unfold bits probe8 maskPairs flattenBits pairBits
  rw [show List.range 8=[0,1,2,3,4,5,6,7] by decide]
  simp [bit_of_sign]
theorem bits_guard (W H k:Nat) (r:Bool) (p:PairPad.Pair):bits (gpGuard W H k r p)=pairBits p:=by
  simp [bits,gpGuard,pairBits,bit_of_sign]
theorem triplet_bits (W H:Nat) (l:List PairPad.Pair) (n k:Nat) (hl:l.length=6*n) (hk:k<n):
    bits (blockAt W H (leftAt l) (rightAt l) (maskAt l) (3*k)++
      blockAt W H (leftAt l) (rightAt l) (maskAt l) (3*k+1)++
      blockAt W H (leftAt l) (rightAt l) (maskAt l) (3*k+2))=
      flattenBits (chunkAt l k):=by
  rw [blockAt_left,blockAt_probe,blockAt_right]
  have h:=congrArg flattenBits ((chunk_decode (chunkAt l k) (chunk_length _ _ _ hl hk)).2)
  simp only [flattenBits,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil] at h
  change bits (gpGuard W H k false (leftAt l k)++gpProbe W H k (maskAt l k)++gpGuard W H k true (rightAt l k))=_
  rw [show bits (gpGuard W H k false (leftAt l k)++gpProbe W H k (maskAt l k)++gpGuard W H k true (rightAt l k))=
    bits (gpGuard W H k false (leftAt l k))++bits (gpProbe W H k (maskAt l k))++bits (gpGuard W H k true (rightAt l k)) by simp [bits,List.map_append]]
  rw [bits_guard,bits_guard,gpProbe,bits_translate,bits_probe]
  exact h
theorem roster_bits_prefix (W H:Nat) (l:List PairPad.Pair) (n:Nat) (hl:l.length=6*n) (j:Nat) (hj:j≤n):
    bits (((List.range (3*j)).map (blockAt W H (leftAt l) (rightAt l) (maskAt l))).flatten)=
      flattenBits ((List.range j).flatMap (chunkAt l)):=by
  induction j with
  | zero=>rfl
  | succ j ih=>
    rw [show 3*(j+1)=3*j+3 by omega,List.range_add,List.map_append,List.flatten_append]
    simp only [List.map_map,Function.comp_def]
    rw [show bits (((List.range (3*j)).map (blockAt W H (leftAt l) (rightAt l) (maskAt l))).flatten++
      ((List.range 3).map (fun x=>blockAt W H (leftAt l) (rightAt l) (maskAt l) (3*j+x))).flatten)=
      bits (((List.range (3*j)).map (blockAt W H (leftAt l) (rightAt l) (maskAt l))).flatten)++
      bits (((List.range 3).map (fun x=>blockAt W H (leftAt l) (rightAt l) (maskAt l) (3*j+x))).flatten) by simp [bits,List.map_append]]
    rw [ih (by omega)]
    have hh:=triplet_bits W H l n j hl (by omega)
    have h3:List.range 3=[0,1,2]:=by decide
    rw [h3]
    simp only [List.map_cons,List.map_nil,List.flatten_cons,List.flatten_nil,Nat.add_zero,List.append_nil]
    rw [←List.append_assoc,hh,List.range_succ,List.flatMap_append]
    simp [flattenBits]
theorem roster_bits (W H:Nat) (l:List PairPad.Pair) (hl:l.length=6*probeN W H):
    bits (roster W H (leftAt l) (rightAt l) (maskAt l)).flatten=flattenBits l:=by
  rw [roster,roster_bits_prefix _ _ _ _ hl _ (by omega),chunk_flatten _ _ hl]
#print axioms triplet_bits
#print axioms roster_bits
end GP2Pop

namespace GP2Pop
open GP2 StrictGuard2 ParityKS
open PairPad (flattenBits flattenBits_length allBalanced allBalanced_count)
open StrictPopulation
def nPad (X Y:Nat):Nat:=6*probeN X Y
def nFill (P:Nat→Nat→Bool) (X Y:Nat):Nat:=((points P X Y).length+12*probeN X Y+6)/2
def zAt (P:Nat→Nat→Bool) (A:Grid) (X Y k:Nat):Int:=halfQuad (oldRaw (GP2Grid.cells P A X Y)) (Int.ofNat (k/(Y+1))) (Int.ofNat (k%(Y+1))) true true
def padOptions (P:Nat→Nat→Bool) (A:Grid) (X Y:Nat):List (List PairPad.Pair):=seq (fun k=>options (zAt P A X Y k)) (probeN X Y)
theorem padOptions_mem (P:Nat→Nat→Bool) (A:Grid) (X Y:Nat) (l:List PairPad.Pair) (hl:l.length=nPad X Y):
    configOK (GP2Grid.cells P A X Y) X Y (leftAt l) (rightAt l) (maskAt l)↔l∈padOptions P A X Y:=by
  rw [padOptions,seq_mem _ (fun _k _l h=>options_fixed_len _ _ h)]
  constructor
  · intro h
    refine ⟨hl,?_⟩
    intro k hk
    have hh:=h k hk
    rw [opt_mem]
    exact ⟨chunk_length _ _ _ hl hk,hh.1,hh.2.1,hh.2.2⟩
  · rintro ⟨hlen,h⟩ k hk
    obtain ⟨_,hP,hQ,hM⟩:=(opt_mem _ _).mp (h k hk)
    exact ⟨hP,hQ,hM⟩
theorem padOptions_count (P:Nat→Nat→Bool) (A:Grid) (X Y:Nat) (hb:outerZero P X Y) (hs:signedCell P A) (hc:capOne (prefGrid A)):
    (padOptions P A X Y).length=8^(probeN X Y):=by
  have hF:fullCap (oldRaw (GP2Grid.cells P A X Y)):=(GP2Grid.cells_fullCap P A X Y hb hs).mpr hc
  exact seq_good_count _ _ (fun k=>hF _ _ _ _)
theorem padOptions_nodup (P:Nat→Nat→Bool) (A:Grid) (X Y:Nat):(padOptions P A X Y).Nodup:=seq_good_nodup _ _
def cfgCloud (P:Nat→Nat→Bool) (X Y:Nat) (q:Cfg):List Event:=
  GP2Grid.gridCloud P (maskGrid (points P X Y) q.1) X Y
    (leftAt q.2.1) (rightAt q.2.1) (maskAt q.2.1)
    (getBit q.2.2.1 0) (getBit q.2.2.1 1) (getBit q.2.2.1 2) (getBit q.2.2.1 3)
    (getBit (flattenBits q.2.2.2))
def valid (P:Nat→Nat→Bool) (X Y:Nat) (q:Cfg):Prop:=q∈cfgs (points P X Y).length (nPad X Y) (nFill P X Y)
theorem fill_length (P:Nat→Nat→Bool) (X Y:Nat) (hb:outerZero P X Y) (q:Cfg) (hq:valid P X Y q):
    (flattenBits q.2.2.2).length=padF (GP2Grid.cells P (maskGrid (points P X Y) q.1) X Y) X Y:=by
  have hs:=mask_signed P X Y q.1 hb
  have he:=GP2Grid.cell_even P _ X Y hb hs
  have hl:=(GP2Grid.cells_props P _ X Y hs).2.1
  have hq':=(cfg_mem _ _ _ _).mp hq
  rw [flattenBits_length,hq'.2.2.2]; unfold nFill padF; omega
theorem bits_old_jitter (P:Nat→Nat→Bool) (X Y:Nat) (b:List Bool) (h:b.length=(points P X Y).length):
    bits (oldJitter (GP2Grid.cells P (maskGrid (points P X Y) b) X Y) X Y)=b:=by
  calc
    _=bitsFrom P (maskGrid (points P X Y) b) X Y:=by
      unfold bits oldJitter GP2Grid.cells bitsFrom
      rw [List.map_map,List.map_map]
      apply List.map_congr_left
      intro z hz
      change decide (maskGrid (points P X Y) b z.1 z.2=1)=(maskGrid (points P X Y) b z.1 z.2==1)
      rw [Bool.eq_iff_iff,decide_eq_true_eq,beq_iff_eq]
    _=b:=mask_right_inverse _ _ _ _ h
theorem cfgCloud_bits (P:Nat→Nat→Bool) (X Y:Nat) (hb:outerZero P X Y) (q:Cfg) (hq:valid P X Y q):
    bits (cfgCloud P X Y q)=cfgBits q:=by
  obtain ⟨h1,h2,h3,h4⟩:=(cfg_mem _ _ _ _).mp hq
  have hf:=fill_length P X Y hb q hq
  unfold cfgCloud GP2Grid.gridCloud cloud core
  simp only [bits,List.map_append]
  change bits (oldJitter (GP2Grid.cells P (maskGrid (points P X Y) q.1) X Y) X Y)++
    bits (roster X Y (leftAt q.2.1) (rightAt q.2.1) (maskAt q.2.1)).flatten++
    bits (sdummy (gpBox X Y) (getBit q.2.2.1 0) (getBit q.2.2.1 1) (getBit q.2.2.1 2) (getBit q.2.2.1 3))++
    bits (filler _ _ (getBit (flattenBits q.2.2.2)))=_
  rw [bits_old_jitter P X Y q.1 h1,roster_bits _ _ _ h2,dummy_bits _ _ h3,←hf,filler_bits]
  rfl
theorem cfgCloud_signs (P:Nat→Nat→Bool) (X Y:Nat) (hb:outerZero P X Y) (q:Cfg):
    ∀ e∈cfgCloud P X Y q,e.w=1∨e.w= -1:=by
  have hs:=mask_signed P X Y q.1 hb
  have hC:=(GP2Grid.cells_props P _ X Y hs).1
  have hS:=(GP2Grid.cells_props P _ X Y hs).2.2
  intro e he
  unfold cfgCloud GP2Grid.gridCloud cloud at he
  rcases List.mem_append.mp he with he|he
  · rcases List.mem_append.mp he with he|he
    · exact (core_box_sign _ _ _ _ _ _ hC hS e he).2.2
    · exact (sdummy_props _ _ _ _ _).2 e he |>.2.2
  · exact (filler_props _ _ _).2 e he |>.2.2
theorem cfgCloud_balanced (P:Nat→Nat→Bool) (X Y:Nat) (hb:outerZero P X Y) (q:Cfg) (hq:valid P X Y q):
    total (cfgCloud P X Y q)=0↔q∈balancedCfgs (points P X Y).length (nPad X Y) (nFill P X Y):=by
  have hbits:=cfgCloud_bits P X Y hb q hq
  have hlen:=congrArg List.length hbits
  simp only [bits,List.length_map] at hlen
  have hh:=bits_total (cfgCloud P X Y q) (cfgCloud_signs P X Y hb q)
  rw [hbits,hlen,cfg_len _ _ _ _ hq] at hh
  have heven:totalN (points P X Y).length (nPad X Y) (nFill P X Y)%2=0:=by
    have h:=GP2Grid.cell_even P (maskGrid (points P X Y) q.1) X Y hb (mask_signed _ _ _ _ hb)
    simp [GP2Grid.cells] at h
    unfold totalN; omega
  simp only [balancedCfgs,List.mem_filter,beq_iff_eq]
  constructor
  · intro h; exact ⟨hq,by omega⟩
  · intro h; omega
#print axioms padOptions_mem
#print axioms padOptions_count
#print axioms cfgCloud_bits
#print axioms cfgCloud_balanced
end GP2Pop

namespace GP2Pop
open GP2 StrictGuard2 ParityKS StrictPopulation
open PairPad (flattenBits allBalanced allBalanced_count)
noncomputable def good (P:Nat→Nat→Bool) (X Y:Nat):List Cfg:=
    (goodMasks P X Y).flatMap (fun b=>(prodList (padOptions P (maskGrid (points P X Y) b) X Y)
        (prodList dummyGood (allBalanced (nFill P X Y)))).map (fun rest=>(b,rest)))
theorem good_mem (P:Nat→Nat→Bool) (X Y:Nat) (q:Cfg):
    q∈good P X Y↔q.1∈goodMasks P X Y∧q.2.1∈padOptions P (maskGrid (points P X Y) q.1) X Y∧q.2.2.1∈dummyGood∧q.2.2.2∈allBalanced (nFill P X Y):=by
  obtain ⟨a,b,c,d⟩:=q
  simp [good,List.mem_flatMap,List.mem_map,prod_mem]
theorem good_count (P:Nat→Nat→Bool) (X Y:Nat) (hb:outerZero P X Y):
    (good P X Y).length=(goodMasks P X Y).length*8^(probeN X Y)*2*2^(nFill P X Y):=by
  unfold good
  have h:∀ b∈goodMasks P X Y,((prodList (padOptions P (maskGrid (points P X Y) b) X Y)
      (prodList dummyGood (allBalanced (nFill P X Y)))).map (fun rest=>(b,rest))).length=8^(probeN X Y)*2*2^(nFill P X Y):=by
    intro b hb'
    have hcap:=((goodMasks_mem _ _ _ _).mp hb').2
    rw [List.length_map,prod_len,prod_len,padOptions_count P _ X Y hb (mask_signed _ _ _ _ hb) hcap,allBalanced_count]
    simp [dummyGood,Nat.mul_assoc]
  rw [PairPad.list_flatMap_const_length _ _ _ h]
  simp [Nat.mul_assoc]
theorem good_nodup (P:Nat→Nat→Bool) (X Y:Nat):(good P X Y).Nodup:=by
  unfold good
  change List.Pairwise (fun a b=>a≠b) _
  rw [List.pairwise_flatMap]
  refine ⟨?_,?_⟩
  · intro b hb
    rw [List.pairwise_map]
    apply (prod_nodup _ _ (padOptions_nodup P _ X Y) (prod_nodup _ _ (by decide) (balanced_nodup _))).imp
    intro a c h he; exact h (congrArg Prod.snd he)
  · apply (goodMasks_nodup _ _ _).imp
    intro a b h s hs t ht he
    obtain ⟨u,hu,rfl⟩:=List.mem_map.mp hs
    obtain ⟨v,hv,rfl⟩:=List.mem_map.mp ht
    exact h (congrArg Prod.fst he)
theorem good_balanced (P:Nat→Nat→Bool) (X Y:Nat) (hb:outerZero P X Y) (q:Cfg) (h:q∈good P X Y):
    q∈balancedCfgs (points P X Y).length (nPad X Y) (nFill P X Y):=by
  obtain ⟨ha,hp,hd,hf⟩:=(good_mem _ _ _ _).mp h
  have ha':=(goodMasks_mem _ _ _ _).mp ha
  have hp':=(seq_mem _ (fun _k _l h=>options_fixed_len _ _ h) _ _).mp hp
  have hfc:=(balanced_mem _ _).mp hf
  have hd':=dummyGood_props _ hd
  have hcount:=goodMasks_balanced P X Y hb q.1 ha
  have hpc':=seq_bits_count (zAt P (maskGrid (points P X Y) q.1) X Y) (probeN X Y) q.2.1 hp
  have hfc':=balanced_bits_count _ _ hf
  simp only [balancedCfgs,List.mem_filter,beq_iff_eq]
  refine ⟨(cfg_mem _ _ _ _).mpr ⟨ha'.1,hp'.1,hd'.1,hfc.1⟩,?_⟩
  simp [cfgBits,totalN,List.count_append,hpc',hfc',hd'.2,nPad]
  omega
theorem cfgCloud_good (P:Nat→Nat→Bool) (X Y:Nat) (hb:outerZero P X Y) (q:Cfg) (hq:valid P X Y q):
    (total (cfgCloud P X Y q)=0∧groupScore (cfgCloud P X Y q)<3)↔q∈good P X Y:=by
  have hs:=mask_signed P X Y q.1 hb
  obtain ⟨h1,h2,h3,h4⟩:=(cfg_mem _ _ _ _).mp hq
  have hm:∀ k<probeN X Y,maskAt q.2.1 k<256:=fun k hk=>maskAt_bound _ _ _ h2 hk
  have hpad:=padOptions_mem P (maskGrid (points P X Y) q.1) X Y q.2.1 h2
  have hd:=dummy_access q.2.2.1 h3
  have hlen:=fill_length P X Y hb q hq
  have hf:filler (gpBox X Y+4) (padF (GP2Grid.cells P (maskGrid (points P X Y) q.1) X Y) X Y) (getBit (flattenBits q.2.2.2))=
        filler (gpBox X Y+4) (flattenBits q.2.2.2).length (getBit (flattenBits q.2.2.2)):=by rw [hlen]
  unfold cfgCloud
  rw [GP2Grid.gridCloud_good _ _ _ _ hb hs _ _ _ _ _ _ _ _ hm,hpad,hf,good_mem]
  have hF:=filler_sign_pairZero (filler (gpBox X Y+4) (flattenBits q.2.2.2).length (getBit (flattenBits q.2.2.2))) q.2.2.2
    (fun e he=>(filler_props _ _ _).2 e he |>.2.2) (filler_bits _ _)
  rw [hF,balanced_mem (nFill P X Y) q.2.2.2,goodMasks_mem]
  change (capOne (prefGrid (maskGrid (points P X Y) q.1))∧_∧(((getBit q.2.2.1 0).toNat+2*(getBit q.2.2.1 1).toNat+4*(getBit q.2.2.1 2).toNat+8*(getBit q.2.2.1 3).toNat=5)∨
     ((getBit q.2.2.1 0).toNat+2*(getBit q.2.2.1 1).toNat+4*(getBit q.2.2.1 2).toNat+8*(getBit q.2.2.1 3).toNat=10))∧_)↔_
  rw [hd]; simp [h1,h4]
#print axioms good_count
#print axioms good_balanced
#print axioms cfgCloud_good
end GP2Pop

namespace GP2Pop
open GP2 StrictGuard2 ParityKS StrictPopulation
open PairPad (flattenBits allBalanced allBalanced_count)
def xy (e:Event):Int×Int:=(e.x,e.y)
theorem blockAt_coords (W H:Nat) (p q r s:Nat→PairPad.Pair) (m n:Nat→Nat) (t:Nat):
    (blockAt W H p q m t).map xy=(blockAt W H r s n t).map xy:=by
  unfold blockAt
  split
  · rfl
  · split
    · simp [gpProbe,translate,probe8,List.map_map,Function.comp_def,xy]
    · rfl
theorem roster_coords (W H:Nat) (p q r s:Nat→PairPad.Pair) (m n:Nat→Nat):
    (roster W H p q m).flatten.map xy=(roster W H r s n).flatten.map xy:=by
  unfold roster
  rw [List.map_flatten,List.map_flatten,List.map_map,List.map_map]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro t ht
  exact blockAt_coords _ _ _ _ _ _ _ _ _
theorem cfgCloud_coords (P:Nat→Nat→Bool) (X Y:Nat) (q r:Cfg):
    (cfgCloud P X Y q).map xy=(cfgCloud P X Y r).map xy:=by
  unfold cfgCloud GP2Grid.gridCloud cloud core
  simp only [List.map_append,roster_coords X Y (leftAt q.2.1) (rightAt q.2.1) (leftAt r.2.1) (rightAt r.2.1) (maskAt q.2.1) (maskAt r.2.1)]
  simp [oldJitter,jitter,GP2Grid.cells,sdummy,shift,shiftEvent,dummy,filler,padF,List.map_map,Function.comp_def,xy]
theorem cells_coordinate_nodup (P:Nat→Nat→Bool) (A:Grid) (X Y:Nat):
    (GP2Grid.cells P A X Y).Pairwise (fun a b=>a.i≠b.i∨a.j≠b.j):=by
  unfold GP2Grid.cells
  rw [List.pairwise_map]
  apply (List.nodup_iff_pairwise_ne.mp (points_nodup P X Y)).imp
  intro a b h
  change a.1≠b.1∨a.2≠b.2
  by_cases h1:a.1=b.1
  · right; intro h2; exact h (Prod.ext h1 h2)
  · exact Or.inl h1
theorem cfgCloud_distinct (P:Nat→Nat→Bool) (X Y:Nat) (hb:outerZero P X Y) (q:Cfg):
    distinct (cfgCloud P X Y q):=by
  have hs:=mask_signed P X Y q.1 hb
  have hp:=GP2Grid.cells_props P _ X Y hs
  exact cloud_distinct _ _ _ _ _ _ _ _ _ _ _ hp.1 (cells_coordinate_nodup _ _ _ _) hp.2.2
noncomputable def tail (P:Nat→Nat→Bool) (X Y:Nat):List Cfg:=by
  classical
  exact (balancedCfgs (points P X Y).length (nPad X Y) (nFill P X Y)).filter (fun q=>decide (3≤groupScore (cfgCloud P X Y q)))
noncomputable def low (P:Nat→Nat→Bool) (X Y:Nat):List Cfg:=by
  classical
  exact (balancedCfgs (points P X Y).length (nPad X Y) (nFill P X Y)).filter (fun q=>decide (groupScore (cfgCloud P X Y q)<3))
theorem low_perm (P:Nat→Nat→Bool) (X Y:Nat) (hb:outerZero P X Y):(low P X Y).Perm (good P X Y):=by
  have hn:(low P X Y).Nodup:=((cfg_nodup _ _ _).filter _).filter _
  have hm:=good_nodup P X Y
  rw [List.perm_iff_count]
  intro q
  rw [hn.count,hm.count]
  have h:q∈low P X Y↔q∈good P X Y:=by
    constructor
    · intro h
      have h':=List.mem_filter.mp h
      have hq:valid P X Y q:=(List.mem_filter.mp h'.1).1
      exact (cfgCloud_good P X Y hb q hq).mp ⟨(cfgCloud_balanced P X Y hb q hq).mpr h'.1,of_decide_eq_true h'.2⟩
    · intro h
      have hq:=good_balanced P X Y hb q h
      have hq':valid P X Y q:=(List.mem_filter.mp hq).1
      exact List.mem_filter.mpr ⟨hq,decide_eq_true ((cfgCloud_good P X Y hb q hq').mpr h).2⟩
  simp [h]
def nObs (P:Nat→Nat→Bool) (X Y:Nat):Nat:=totalN (points P X Y).length (nPad X Y) (nFill P X Y)
def pop (P:Nat→Nat→Bool) (X Y:Nat):List Cfg:=balancedCfgs (points P X Y).length (nPad X Y) (nFill P X Y)
theorem tail_exact (P:Nat→Nat→Bool) (X Y:Nat) (hb:outerZero P X Y):
    (tail P X Y).length+(goodMasks P X Y).length*8^(probeN X Y)*2*2^(nFill P X Y)=pascalChoose (nObs P X Y) (nObs P X Y/2):=by
  have h:=(low_perm P X Y hb).length_eq
  rw [good_count P X Y hb] at h
  unfold nObs
  rw [←h,←balancedCfgs_count]
  unfold tail low
  generalize (balancedCfgs (points P X Y).length (nPad X Y) (nFill P X Y))=pop
  induction pop with
  | nil=>rfl
  | cons q l ih=>
    by_cases hh:3≤groupScore (cfgCloud P X Y q)
    · simp [hh]; omega
    · have hh':groupScore (cfgCloud P X Y q)<3:=by omega
      simp [hh,hh']; omega
theorem population_surj (P:Nat→Nat→Bool) (X Y:Nat) (b:List Bool) (hb:b∈fixedLabels (nObs P X Y) (nObs P X Y/2)):
    ∃ q∈pop P X Y,cfgBits q=b:=by
  obtain ⟨hl,hcnt⟩:=(fixedLabels_mem _ _ _).mp hb
  obtain ⟨q,hq,he⟩:=cfg_bits_surj _ _ _ _ hl
  refine ⟨q,?_,he⟩
  unfold pop balancedCfgs
  exact List.mem_filter.mpr ⟨hq,by rw [he]; simpa [nObs] using hcnt⟩
theorem population_properties (P:Nat→Nat→Bool) (X Y:Nat) (hb:outerZero P X Y) (obs:Cfg):
    (pop P X Y).length=pascalChoose (nObs P X Y) (nObs P X Y/2)∧
    (∀ q∈pop P X Y,(cfgBits q).length=nObs P X Y∧(cfgBits q).count true=nObs P X Y/2∧
      bits (cfgCloud P X Y q)=cfgBits q∧(cfgCloud P X Y q).map xy=(cfgCloud P X Y obs).map xy∧distinct (cfgCloud P X Y q))∧
    (∀ q∈pop P X Y,∀ r∈pop P X Y,cfgBits q=cfgBits r→q=r)∧
    (∀ b∈fixedLabels (nObs P X Y) (nObs P X Y/2),∃ q∈pop P X Y,cfgBits q=b):=by
  refine ⟨balancedCfgs_count _ _ _,?_,?_,population_surj P X Y⟩
  · intro q hq
    have hh:=List.mem_filter.mp hq
    exact ⟨cfg_len _ _ _ _ hh.1,beq_iff_eq.mp hh.2,cfgCloud_bits P X Y hb q hh.1,cfgCloud_coords P X Y q obs,cfgCloud_distinct P X Y hb q⟩
  · intro q hq r hr h
    exact cfg_bits_inj _ _ _ _ _ (List.mem_filter.mp hq).1 (List.mem_filter.mp hr).1 h
#print axioms cfgCloud_distinct
#print axioms tail_exact
#print axioms population_properties
end GP2Pop

namespace GP2Pop
open GP2 StrictGuard2 ParityKS StrictPopulation
open PairPad (flattenBits allBalanced)
theorem observed (P:Nat→Nat→Bool) (X Y:Nat) (hb:outerZero P X Y) (A:Grid) (hs:signedCell P A) (hc:capOne (prefGrid A)):
    ∃ q∈pop P X Y,groupScore (cfgCloud P X Y q)=3:=by
  let b:=bitsFrom P A X Y
  have hB:b∈goodMasks P X Y:=by
    apply (goodMasks_mem _ _ _ _).mpr
    refine ⟨by simp [b,bitsFrom],?_⟩
    unfold b
    rw [mask_left_inverse _ _ _ _ hb hs]
    exact hc
  have hPos:0<(good P X Y).length:=by
    rw [good_count P X Y hb]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (List.length_pos_of_mem hB) (Nat.pow_pos (by decide))) (by decide)) (Nat.pow_pos (by decide))
  obtain ⟨r,hr⟩:=List.exists_mem_of_ne_nil _ (List.length_pos_iff.mp hPos)
  obtain ⟨h1,h2,h3,h4⟩:=(good_mem _ _ _ _).mp hr
  let q:Cfg:=(r.1,r.2.1,[false,false,true,true],r.2.2.2)
  have hq:valid P X Y q:=(cfg_mem _ _ _ _).mpr ⟨((goodMasks_mem _ _ _ _).mp h1).1,
     ((seq_mem _ (fun _k _l h=>options_fixed_len _ _ h) _ _).mp h2).1,rfl,((balanced_mem _ _).mp h4).1⟩
  obtain ⟨hq1,hq2,hq3,hq4⟩:=(cfg_mem _ _ _ _).mp hq
  have hp:configOK (GP2Grid.cells P (maskGrid (points P X Y) q.1) X Y) X Y
      (leftAt q.2.1) (rightAt q.2.1) (maskAt q.2.1):=(padOptions_mem _ _ _ _ _ hq2).mpr h2
  have hm:∀ k<probeN X Y,maskAt q.2.1 k<256:=fun k hk=>maskAt_bound _ _ _ hq2 hk
  have hF:capOne (prefGrid (maskGrid (points P X Y) q.1)):=((goodMasks_mem _ _ _ _).mp h1).2
  have hlen:=fill_length P X Y hb q hq
  have hPair:pairZero (filler (gpBox X Y+4) (padF (GP2Grid.cells P (maskGrid (points P X Y) q.1) X Y) X Y) (getBit (flattenBits q.2.2.2))):=by
    rw [←hlen]
    apply (filler_sign_pairZero _ _ (fun e he=>(filler_props _ _ _).2 e he |>.2.2) (filler_bits _ _)).mpr
    exact ((balanced_mem _ _).mp h4).2
  have hh:=GP2Grid.gridCloud_obs P _ X Y hb (mask_signed _ _ _ _ hb) _ _ _ _ hm hF hp hPair
  have hT:total (cfgCloud P X Y q)=0∧groupScore (cfgCloud P X Y q)=3:=hh
  exact ⟨q,(cfgCloud_balanced P X Y hb q hq).mp hT.1,hT.2⟩
#print axioms observed
end GP2Pop

namespace GP2Pop
open GP2 StrictGuard2 ParityKS StrictPopulation
def GPCount (P:Nat→Nat→Bool) (X Y v:Nat) (ports:List (List Nat)):Prop:=
    ∃ obs∈pop P X Y,groupScore (cfgCloud P X Y obs)=3∧
      (pop P X Y).length=pascalChoose (nObs P X Y) (nObs P X Y/2)∧
      (tail P X Y).length+cspValue v ports*8^(probeN X Y)*2*2^(nFill P X Y)=(pop P X Y).length∧
      (∀ q∈pop P X Y,(cfgBits q).length=nObs P X Y∧(cfgBits q).count true=nObs P X Y/2∧
        bits (cfgCloud P X Y q)=cfgBits q∧(cfgCloud P X Y q).map xy=(cfgCloud P X Y obs).map xy∧distinct (cfgCloud P X Y q))∧
      (∀ q∈pop P X Y,∀ r∈pop P X Y,cfgBits q=cfgBits r→q=r)∧
      (∀ b∈fixedLabels (nObs P X Y) (nObs P X Y/2),∃ q∈pop P X Y,cfgBits q=b)
theorem nObs_exact (P:Nat→Nat→Bool) (X Y:Nat) (hb:outerZero P X Y):
    nObs P X Y=2*(points P X Y).length+24*probeN X Y+10:=by
  let A:=maskGrid (points P X Y) (List.replicate (points P X Y).length false)
  have h:=GP2Grid.cell_even P A X Y hb (mask_signed _ _ _ _ hb)
  simp [GP2Grid.cells] at h
  unfold nObs totalN nPad nFill
  omega
theorem certified_gp_count (P:Nat→Nat→Bool) (X Y:Nat)
    (R:XY→Ref) (roots:List XY) (roster:List (List XY)) (v:Nat)
    (ports:List (List Nat)) (place:Nat→XY→XY) (wires:List (XY×XY))
    (h:FactorGeometry P R roots roster v ports place wires) (hb:outerZero P X Y):
    GPCount P X Y v ports:=by
  obtain ⟨A,hs,hc⟩:=certified_grid_observation P X Y R roots roster v ports place wires h hb
  obtain ⟨obs,hobs,hscore⟩:=observed P X Y hb A hs hc
  obtain ⟨hlen,hpop,hinj,hsurj⟩:=population_properties P X Y hb obs
  have ht:=tail_exact P X Y hb
  rw [certified_factor_count P X Y R roots roster v ports place wires h hb] at ht
  exact ⟨obs,hobs,hscore,hlen,by rw [hlen]; exact ht,hpop,hinj,hsurj⟩
theorem labeledDrawing_gpCount (D:GridUnitLayout) (v:Nat) (ports:List (List Nat)) (L:LabeledDrawing D v ports)
    (hl:ports.length=D.factorNodes.length) (hn:D.nodes.Nodup) (hc:PortCoverage D)
    (hpc:∀ g:Nat,∀ hg:g<ports.length,ports[g].length=4)
    (hpb:∀ g:Nat,∀ hg:g<ports.length,∀ i∈ports[g],i<v):
    GPCount (gadgetPar D.active) (layoutX D) (layoutY D) v ports:=by
  exact certified_gp_count (gadgetPar D.active) (layoutX D) (layoutY D) _ _ _ v ports _ _
    (labeledDrawing_geometry D v ports L hl hn hc hpc hpb) (layout_outerZero D)
theorem rawDrawing_gpFF (D:GridUnitLayout) (v:Nat) (ports:List (List Nat)) (roots:List SiteLoc) (label:SiteLoc→Nat)
    (hl:ports.length=D.factorNodes.length) (hn:D.nodes.Nodup) (hc:PortCoverage D)
    (hpc:∀ g:Nat,∀ hg:g<ports.length,ports[g].length=4)
    (hpb:∀ g:Nat,∀ hg:g<ports.length,∀ i∈ports[g],i<v)
    (count:roots.length=v+6*ports.length) (uniqueRoots:roots.Nodup)
    (rootValid:∀ s∈roots,validLoc D s) (rootLabel:∀ i:Nat,∀ hi:i<roots.length,label roots[i]=i)
    (rootBit:∀ s∈roots,locBit D s=false)
    (bound:∀ s,validLoc D s→label s<roots.length)
    (walk:∀ s,∀ hs:validLoc D s,LocalSkeletonWalk D (roots[label s]'(bound s hs)) s)
    (tileLabel:∀ z∈D.nodes,∀ a∈tileWires (D.tile z).1,label (z,a.1)=label (z,a.2))
    (edgeLabel:∀ e∈D.edges,label (edgeStartLoc D e)=label (edgeEndLoc D e))
    (factorLabel:∀ g:Nat,∀ hg:g<ports.length,∀ hz:g<D.factorNodes.length,∀ p∈gadgetF,
      let j:=(gadgetIndices v g ports[g])[gadgetF.idxOf p]?.getD 0; label (D.factorNodes[g],p)=j):
    GPCount (gadgetPar (reparityLayout D).active) (layoutX (reparityLayout D)) (layoutY (reparityLayout D)) v ports:=by
  exact labeledDrawing_gpCount (reparityLayout D) v ports
    (reparityLabels D v ports roots label count uniqueRoots rootValid rootLabel rootBit bound walk tileLabel edgeLabel factorLabel)
      hl hn (reparity_portCoverage D hc) hpc hpb
#print axioms nObs_exact
#print axioms certified_gp_count
#print axioms rawDrawing_gpFF
end GP2Pop

end
