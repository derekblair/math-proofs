import BaseOneCatalogueChecker

namespace BaseOneCatalogue.Standard

open BaseOneCatalogue

structure CertifiedEntry where
  entry : Entry
  validation : entry.valid = true

structure Reference where
  coordinate : Fin 3
  entry : CertifiedEntry

def stamp (rs : List Row) (ref : Reference) : Bool :=
  ref.entry.entry.ps.all fun p => (rs.map (pick ref.coordinate)).contains p

structure FilterProof where
  norm : NormRow
  target : Sum Nat Reference

structure ReducedTest where
  test : Test
  allowed : Array Row
  filters : List FilterProof

def checkFilter (allowed : Array Row) (r : Row) (f : FilterProof) : Bool :=
  NormRow.valid r f.norm &&
    match f.target with
    | .inl i => decide (allowed[i]? = some (NormRow.rest f.norm))
    | .inr ref => stamp [NormRow.rest f.norm] ref

def checkFilters (allowed : Array Row) :
    List Row → List FilterProof → Bool
  | [], [] => true
  | r::rs, f::fs => checkFilter allowed r f && checkFilters allowed rs fs
  | _, _ => false

def ReducedTest.valid (r : ReducedTest) : Bool :=
  checkFilters r.allowed r.test.rows r.filters

abbrev Route := Sum Reference (Nat × List Reference)

def checkThird (a b : Row) : List Row → List Reference → Bool
  | [], [] => true
  | q::qs, k::ks => stamp [a,b,q] k && checkThird a b qs ks
  | _, _ => false

def checkRoute (alternatives : Array ReducedTest) (a b : Row)
    (rt : Route) : Bool :=
  match rt with
  | .inl k => stamp [a,b] k
  | .inr (i,ks) =>
    match alternatives[i]? with
    | none => false
    | some t => checkThird a b t.allowed.toList ks

def checkRoutes (alternatives : Array ReducedTest) (a : Row) :
    List Row → List Route → Bool
  | [], [] => true
  | b::bs, r::rs => checkRoute alternatives a b r &&
      checkRoutes alternatives a bs rs
  | _, _ => false

def checkAllRoutes (alternatives : Array ReducedTest) (bs : List Row) :
    List Row → List (List Route) → Bool
  | [], [] => true
  | a::as, rs::rss => checkRoutes alternatives a bs rs &&
      checkAllRoutes alternatives bs as rss
  | _, _ => false

section Sound

variable {K₁ K₂ K₃ : Type*} [Field K₁] [Field K₂] [Field K₃]
variable (x : K₁) (y : K₂) (z : K₃)


theorem stamp_sound (rs : List Row) (k : Reference) (h : stamp rs k = true)
    (hx : Domain x) (hy : Domain y) (hz : Domain z)
    (hr : ∀ r ∈ rs, Holds x y z r) : False := by
  let e := k.entry.entry
  have hxmem : ∀ p ∈ e.ps, p ∈ rs.map (pick k.coordinate) := by
    intro p hp
    exact List.contains_iff_mem.mp (List.all_eq_true.mp h p hp)
  have kval := k.entry.validation
  rcases k with ⟨⟨d,hd⟩,j⟩
  have hd' : d=0 ∨ d=1 ∨ d=2 := by omega
  rcases hd' with rfl|rfl|rfl
  · apply e.cert.sound e.ps kval x hx.nz hx.n1 hx.odd
    intro p hp
    obtain ⟨r,hr',rfl⟩ := List.mem_map.mp (hxmem p hp)
    exact (hr r hr').1
  · apply e.cert.sound e.ps kval y hy.nz hy.n1 hy.odd
    intro p hp
    obtain ⟨r,hr',rfl⟩ := List.mem_map.mp (hxmem p hp)
    exact (hr r hr').2.1
  · apply e.cert.sound e.ps kval z hz.nz hz.n1 hz.odd
    intro p hp
    obtain ⟨r,hr',rfl⟩ := List.mem_map.mp (hxmem p hp)
    exact (hr r hr').2.2

theorem filter_sound 
    (allowed : Array Row)
    (hx : Domain x) (hy : Domain y) (hz : Domain z)
    (r : Row) (f : FilterProof) (h : checkFilter allowed r f = true)
    (hr : Holds x y z r) : ∃ q ∈ allowed.toList, Holds x y z q := by
  obtain ⟨hn,hi⟩ := Bool.and_eq_true_iff.mp h
  have hr' := NormRow.sound x y z r f.norm hn hx hy hz hr
  cases hf : f.target with
  | inl i =>
    have hav : allowed[i]? = some (NormRow.rest f.norm) := by
      exact of_decide_eq_true (by simpa [hf] using hi)
    exact ⟨_,List.mem_of_getElem? (by simpa using hav),hr'⟩
  | inr k =>
    exfalso
    apply stamp_sound x y z [NormRow.rest f.norm] k (by simpa [hf] using hi)
      hx hy hz
    intro q hq
    simpa using (List.mem_singleton.mp hq ▸ hr')

theorem filters_sound 
    (allowed : Array Row)
    (hx : Domain x) (hy : Domain y) (hz : Domain z)
    (rows : List Row) (fs : List FilterProof) (h : checkFilters allowed rows fs = true)
    (r : Row) (hr : r∈rows) (hp : Holds x y z r) :
    ∃ q ∈ allowed.toList, Holds x y z q := by
  induction rows generalizing fs with
  | nil => simp at hr
  | cons q rows ih =>
    cases fs with
    | nil => simp [checkFilters] at h
    | cons f fs =>
      obtain ⟨h0,h1⟩ := Bool.and_eq_true_iff.mp h
      rcases List.mem_cons.mp hr with e|hr
      · subst r
        exact filter_sound x y z allowed hx hy hz q f h0 hp
      · exact ih fs h1 hr

theorem third_sound 

    (hx : Domain x) (hy : Domain y) (hz : Domain z)
    (a b : Row) (ha : Holds x y z a) (hb : Holds x y z b)
    (rows : List Row) (refs : List Reference)
    (h : checkThird a b rows refs = true) :
    ∀ r ∈ rows, ¬Holds x y z r := by
  induction rows generalizing refs with
  | nil => simp
  | cons q qs ih =>
    cases refs with
    | nil => simp [checkThird] at h
    | cons k ks =>
      obtain ⟨h0,h1⟩ := Bool.and_eq_true_iff.mp h
      intro r hr hrr
      rcases List.mem_cons.mp hr with e|hh
      · subst r
        exact stamp_sound x y z [a,b,q] k h0 hx hy hz (by
          intro s hs
          simp only [List.mem_cons,List.mem_nil_iff,or_false] at hs
          rcases hs with rfl|rfl|rfl <;> assumption)
      · exact ih ks h1 r hh hrr

theorem route_sound (alts : Array ReducedTest)

    (hal : ∀ t ∈ alts.toList, t.valid = true)
    (hx : Domain x) (hy : Domain y) (hz : Domain z)
    (a b : Row) (ha : Holds x y z a) (hb : Holds x y z b)
    (rt : Route) (h : checkRoute alts a b rt = true) :
    ∃ t ∈ alts.toList, ∀ r ∈ t.test.rows, ¬Holds x y z r := by
  cases rt with
  | inl k =>
    exfalso
    exact stamp_sound x y z [a,b] k h hx hy hz (by
      intro s hs
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hs
      rcases hs with rfl|rfl <;> assumption)
  | inr ik =>
    obtain ⟨i,ks⟩ := ik
    unfold checkRoute at h
    cases hi : alts[i]? with
    | none => simp [hi] at h
    | some t =>
      have hmem : t∈alts.toList := List.mem_of_getElem? (by simpa using hi)
      refine ⟨t,hmem,?_⟩
      intro r hr hs
      obtain ⟨q,hq,hs'⟩ := filters_sound x y z t.allowed hx hy hz _
        _ (hal t hmem) r hr hs
      exact third_sound x y z hx hy hz a b ha hb _ _ (by simpa [hi] using h) q hq hs'

theorem routes_sound (alts : Array ReducedTest)

    (hal : ∀ t ∈ alts.toList, t.valid = true)
    (hx : Domain x) (hy : Domain y) (hz : Domain z)
    (a b : Row) (ha : Holds x y z a) (hb : Holds x y z b)
    (bs : List Row) (hmem : b ∈ bs) (rs : List Route)
    (h : checkRoutes alts a bs rs = true) :
    ∃ t ∈ alts.toList, ∀ r ∈ t.test.rows, ¬Holds x y z r := by
  induction bs generalizing rs with
  | nil => simp at hmem
  | cons c bs ih =>
    cases rs with
    | nil => simp [checkRoutes] at h
    | cons r rs =>
      obtain ⟨h0,h1⟩ := Bool.and_eq_true_iff.mp h
      rcases List.mem_cons.mp hmem with e|hm
      · subst c; exact route_sound x y z alts hal hx hy hz a b ha hb r h0
      · exact ih hm rs h1

theorem allRoutes_sound (alts : Array ReducedTest)

    (hal : ∀ t ∈ alts.toList, t.valid = true)
    (hx : Domain x) (hy : Domain y) (hz : Domain z)
    (a b : Row) (ha : Holds x y z a) (hb : Holds x y z b)
    (as bs : List Row) (hma : a ∈ as) (hmb : b∈bs) (rs : List (List Route))
    (h : checkAllRoutes alts bs as rs = true) :
    ∃ t ∈ alts.toList, ∀ r ∈ t.test.rows, ¬Holds x y z r := by
  induction as generalizing rs with
  | nil => simp at hma
  | cons c as ih =>
    cases rs with
    | nil => simp [checkAllRoutes] at h
    | cons r rs =>
      obtain ⟨h0,h1⟩ := Bool.and_eq_true_iff.mp h
      rcases List.mem_cons.mp hma with e|hm
      · subst c; exact routes_sound x y z alts hal hx hy hz a b ha hb bs hmb r h0
      · exact ih hm rs h1

theorem certificate_gives_root (first second : ReducedTest)
    (alts : Array ReducedTest) (plan : List (List Route))

    (hfirst : first.valid = true) (hsecond : second.valid = true)
    (hal : ∀ t ∈ alts.toList, t.valid = true)
    (hplan : checkAllRoutes alts second.allowed.toList first.allowed.toList plan = true)
    (hx : Domain x) (hy : Domain y) (hz : Domain z) :
    ∃ t ∈ first::second::alts.toList,
      (BaseOneTape.proper (Actual x y z) t.test.word
        (false,(t.test.a:K₁),(t.test.b:K₂),(t.test.c:K₃))).Nodup := by
  classical
  by_cases h0 : ∀ r ∈ first.test.rows, ¬Holds x y z r
  · exact ⟨first,by simp,testRows_detect x y z hx.nz hy.nz hz.nz _ _ _ _ h0⟩
  by_cases h1 : ∀ r ∈ second.test.rows, ¬Holds x y z r
  · exact ⟨second,by simp,testRows_detect x y z hx.nz hy.nz hz.nz _ _ _ _ h1⟩
  push_neg at h0 h1
  obtain ⟨r,hr,hr0⟩ := h0
  obtain ⟨s,hs,hs0⟩ := h1
  obtain ⟨a,ha,ha0⟩ := filters_sound x y z first.allowed hx hy hz _
    _ hfirst r hr hr0
  obtain ⟨b,hb,hb0⟩ := filters_sound x y z second.allowed hx hy hz _
    _ hsecond s hs hs0
  obtain ⟨t,ht,hn⟩ := allRoutes_sound x y z alts hal hx hy hz
    a b ha0 hb0 _ _ ha hb plan hplan
  exact ⟨t,by simp [ht],testRows_detect x y z hx.nz hy.nz hz.nz _ _ _ _ hn⟩


end Sound

#print axioms certificate_gives_root
end BaseOneCatalogue.Standard

namespace BaseOneCatalogue.Standard

theorem checkFilters_append (allowed : Array Row) (xs ys : List Row)
    (fs gs : List FilterProof) (hx : checkFilters allowed xs fs = true)
    (hy : checkFilters allowed ys gs = true) :
    checkFilters allowed (xs++ys) (fs++gs) = true := by
  induction xs generalizing fs with
  | nil =>
    cases fs with
    | nil => simpa using hy
    | cons f fs => simp [checkFilters] at hx
  | cons x xs ih =>
    cases fs with
    | nil => simp [checkFilters] at hx
    | cons f fs =>
      obtain ⟨hx0,hx1⟩ := Bool.and_eq_true_iff.mp hx
      exact Bool.and_eq_true_iff.mpr ⟨hx0,ih _ hx1⟩

def checkChunks (allowed : Array Row) (rs : List Row) : List (List FilterProof) → Bool
  | [] => rs.isEmpty
  | fs::rest => checkFilters allowed (rs.take fs.length) fs &&
      checkChunks allowed (rs.drop fs.length) rest

theorem checkChunks_sound (allowed : Array Row) (rs : List Row) (cs : List (List FilterProof))
    (h : checkChunks allowed rs cs = true) :
    checkFilters allowed rs cs.flatten = true := by
  induction cs generalizing rs with
  | nil => cases rs <;> simp_all [checkChunks,checkFilters]
  | cons fs cs ih =>
    obtain ⟨h0,h1⟩ := Bool.and_eq_true_iff.mp h
    have h2 := checkFilters_append allowed _ _ fs cs.flatten h0 (ih _ h1)
    simpa only [List.take_append_drop,List.flatten_cons] using h2

theorem checkRoutes_append (alts : Array ReducedTest) (a : Row) (bs cs : List Row)
    (rs ss : List Route) (hb : checkRoutes alts a bs rs = true)
    (hc : checkRoutes alts a cs ss = true) :
    checkRoutes alts a (bs++cs) (rs++ss) = true := by
  induction bs generalizing rs with
  | nil =>
    cases rs with
    | nil => simpa using hc
    | cons r rs => simp [checkRoutes] at hb
  | cons b bs ih =>
    cases rs with
    | nil => simp [checkRoutes] at hb
    | cons r rs =>
      obtain ⟨h0,h1⟩ := Bool.and_eq_true_iff.mp hb
      exact Bool.and_eq_true_iff.mpr ⟨h0,ih _ h1⟩

def routeChunks (alts : Array ReducedTest) (a : Row) (bs : List Row) : List (List Route) → Bool
  | [] => bs.isEmpty
  | rs::rss => checkRoutes alts a (bs.take rs.length) rs &&
      routeChunks alts a (bs.drop rs.length) rss

theorem routeChunks_sound (alts : Array ReducedTest) (a : Row) (bs : List Row)
    (cs : List (List Route)) (h : routeChunks alts a bs cs = true) :
    checkRoutes alts a bs cs.flatten = true := by
  induction cs generalizing bs with
  | nil => cases bs <;> simp_all [routeChunks,checkRoutes]
  | cons rr cs ih =>
    obtain ⟨h0,h1⟩ := Bool.and_eq_true_iff.mp h
    have h2 := checkRoutes_append alts a _ _ rr cs.flatten h0 (ih _ h1)
    simpa only [List.take_append_drop,List.flatten_cons] using h2

#print axioms checkChunks_sound
#print axioms routeChunks_sound
end BaseOneCatalogue.Standard
