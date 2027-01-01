import HasseViewIndex

/-! A step's word omits addresses. Pair it with its source label
before decoding. Agreement of the two chronological projections
suffices, even if identical words refer to different stacks. -/
namespace HasseCounting.Stack.Replay.Batch
open Actions

variable {K L : Type}

abbrev PathTag (K L : Type) := L → Path K → ℕ

def edgeTag [DecidableEq K] (P : Program K L) (f : PathTag K L) (e : Edge K L) : ℕ :=
  match e.1.l with
  | none => 0
  | some l => f l (actions (P l) e.1.stk)

/-- Only the observation changes. Keep the search result, row count
and all affine lengths, including for a tag that merges many words. -/
def TileView.recode (x : TileView K L) (P : Program K L) (f : PathTag K L) : Tile :=
  ⟨x.bands.map (fun b => (b.band.1,f b.label (wordPath (P b.label) b.band.2))),x.count⟩

theorem TileView.solid_recode (x : TileView K L) (P : Program K L) (f : PathTag K L)
    (h : x.tile.Solid) : (x.recode P f).Solid := by
  unfold Tile.Solid at h ⊢
  simp only [TileView.tile,TileView.recode] at h ⊢
  apply List.all_eq_true.mpr
  intro b mem
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp mem
  exact List.all_eq_true.mp h v.band (List.mem_map.mpr ⟨v,hv,rfl⟩)

private def visits (xs : List (TileView K L)) : List (BandView K L) :=
  xs.flatMap fun x => (List.range x.count).flatMap fun i =>
    x.bands.flatMap fun b => (List.range (b.band.1.size i)).map fun _ => b

private theorem visits_map (xs : List (TileView K L)) (g : BandView K L → ℕ) :
    (visits xs).map g =
      (xs.map fun x => Tile.mk (x.bands.map fun b => (b.band.1,g b)) x.count).flatMap
        Tile.expand := by
  simp only [visits,List.map_flatMap,List.flatMap_map,Tile.expand,expand,
    List.map_map,Function.comp_def]
  simp only [List.map_const',List.length_range]

variable [DecidableEq K]

private theorem visits_labels (xs : List (TileView K L)) (P : Program K L) :
    (visits xs).map (fun b => some b.label) =
      (xs.flatMap fun x => x.edges P).map (fun e => e.1.l) := by
  simp only [visits,TileView.edges,rowEdges,BandView.edges,List.map_flatMap,
    List.map_map,Function.comp_def]; rfl

private theorem align (P : Program K L) (f : PathTag K L)
    (bs : List (BandView K L)) (es : List (Edge K L))
    (labels : bs.map (fun b => some b.label) = es.map (fun e => e.1.l))
    (words : bs.map (fun b => b.band.2) = es.map (edgeStamp P)) :
    bs.map (fun b => f b.label (wordPath (P b.label) b.band.2)) = es.map (edgeTag P f) := by
  induction bs generalizing es with
  | nil =>
    cases es with
    | nil => rfl
    | cons e es => contradiction
  | cons b bs ih =>
    cases es with
    | nil => contradiction
    | cons e es =>
      obtain ⟨label,rest⟩ := List.cons.inj labels
      obtain ⟨code,tail⟩ := List.cons.inj words
      dsimp only at label code
      have same : edgeStamp P e = stamp (P b.label) e.1.stk := by
        rw [edgeStamp,← label]
      rw [List.map_cons,List.map_cons,ih es rest tail,code,same,word_path,edgeTag,← label]

/-- A single proof of alignment works for all classifiers, including
a query that singles out one label and one exact sequence of keys. -/
theorem recode_exact (P : Program K L) (xs : List (TileView K L)) (es : List (Edge K L))
    (edges : xs.flatMap (fun x => x.edges P) = es)
    (words : (xs.map TileView.tile).flatMap Tile.expand = es.map (edgeStamp P))
    (f : PathTag K L) :
    (xs.map (fun x => x.recode P f)).flatMap Tile.expand = es.map (edgeTag P f) := by
  have labels := visits_labels xs P
  rw [edges] at labels
  have codes : (visits xs).map (fun b => b.band.2) = es.map (edgeStamp P) := by
    rw [visits_map]
    exact words
  exact (visits_map xs (fun b => f b.label (wordPath (P b.label) b.band.2))).symm.trans
    (align P f (visits xs) es labels codes)

end HasseCounting.Stack.Replay.Batch
