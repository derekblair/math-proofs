-- Checked together with PumpCheck.lean by verify-lean.sh.

namespace PetersenFivePump

private theorem add_clear_bit (x u : Nat) (fresh : x.testBit u=false) :
    ∀ i, (x+2^u).testBit i = (x.testBit i || (2^u).testBit i) := by
  induction u generalizing x with
  | zero =>
    intro i
    have even : x % 2 = 0 := by
      cases e : x%2
      · rfl
      · have h : x%2=1 := by omega
        rw [Nat.mod_two_eq_one_iff_testBit_zero] at h
        rw [h] at fresh
        contradiction
    cases i with
    | zero =>
      have h : (x+1)%2=1 := by omega
      rw [Nat.mod_two_eq_one_iff_testBit_zero] at h
      simpa using h
    | succ i =>
      have div : (x+1)/2=x/2 := by omega
      simp only [Nat.pow_zero,Nat.testBit_add_one,div,Nat.reduceDiv,
        Nat.zero_testBit,Bool.or_false]
  | succ u IH =>
    intro i
    have hdiv : (x+2^(u+1))/2=x/2+2^u := by
      rw [Nat.pow_succ]
      omega
    have hdiv' : (2^(u+1))/2=2^u := by
      rw [Nat.pow_succ]
      omega
    cases i with
    | zero =>
      have bit0 : (2^(u+1)).testBit 0 = false := by simp [Nat.testBit_two_pow]
      have parity : (x+2^(u+1))%2 = x%2 := by
        rw [Nat.pow_succ]
        omega
      have same : (x+2^(u+1)).testBit 0=x.testBit 0 := by
        exact Bool.eq_iff_iff.mpr (by simp only [←Nat.mod_two_eq_one_iff_testBit_zero,parity])
      simp [same,bit0]
    | succ i =>
      simp only [Nat.testBit_add_one,hdiv] at fresh ⊢
      rw [hdiv']
      exact IH (x/2) fresh i

#print axioms add_clear_bit
end PetersenFivePump


namespace PetersenFivePump

/-- A successful strip traversal returns a literal simple path to an exit,
and its visited mask is exactly the previous mask plus the new vertices. -/
theorem follow_sound (l mask : Nat) (a : Array Nat) :
    ∀ fuel prev u seen out nextSeen,
      follow l mask a fuel prev u seen = some (out,nextSeen) →
      ∃ tail : List Nat,
        (u::tail).getLast? = some (2*l+out) ∧
        (u::tail).length≤fuel ∧ (u::tail).Nodup ∧
        (u::tail).IsChain (fun x y => x<2*l ∧ y∈insideNbr l mask a x) ∧
        (∀ z∈u::tail, seen.testBit z=false) ∧
        (∀ z, nextSeen.testBit z = (seen.testBit z || decide (z∈u::tail))) := by
  intro fuel
  induction fuel with
  | zero => intro prev u seen out z h; simp [follow] at h
  | succ f ih =>
    intro prev u seen out bits h
    cases fresh : seen.testBit u with
    | true => simp [follow, fresh] at h
    | false =>
      by_cases he : 2*l≤u
      · simp only [follow,fresh,Bool.false_eq_true,if_false,he,if_true,Option.some.injEq,Prod.mk.injEq] at h
        obtain ⟨eq,eq'⟩ := h
        subst out
        subst bits
        refine ⟨[],?_,by simp,by simp,by simp,?_,?_⟩
        · simp only [List.getLast?_singleton,Option.some.injEq]
          omega
        · intro z hm
          have zEq : z=u := List.mem_singleton.mp hm
          simpa [zEq] using fresh
        · intro z
          rw [add_clear_bit _ _ fresh]
          simp only [Nat.testBit_two_pow,List.mem_singleton]
          by_cases eq : z=u
          · subst z; simp
          · simp [eq,Ne.symm eq]
      · simp only [follow,fresh,Bool.false_eq_true,if_false,he] at h
        generalize shape : (insideNbr l mask a u).filter (· != prev) = xs at h
        cases xs with
        | nil => simp at h
        | cons v tail =>
          cases tail with
          | cons w tail => simp at h
          | nil =>
            obtain ⟨more,hLast,hlen,hnod,hChain,absent,bitsEq⟩ :=
              ih u v (seen+2^u) out bits h
            have mem : v∈insideNbr l mask a u := by
              have hh : v∈ (insideNbr l mask a u).filter (· != prev) := by simp [shape]
              exact (List.mem_filter.mp hh).1
            have umiss : u∉v::more := by
              intro hu
              have bad := absent u hu
              rw [add_clear_bit _ _ fresh] at bad
              simp at bad
            refine ⟨v::more,by simpa using hLast,by simpa using Nat.succ_le_succ hlen,
              List.nodup_cons.mpr ⟨umiss,hnod⟩,
              List.IsChain.cons_cons ⟨by omega,mem⟩ hChain, ?_, ?_⟩
            · intro z zm
              rcases List.mem_cons.mp zm with rfl|zt
              · exact fresh
              · have hh := absent z zt
                rw [add_clear_bit _ _ fresh] at hh
                exact (Bool.or_eq_false_iff.mp hh).1
            · intro z
              rw [bitsEq,add_clear_bit _ _ fresh,Nat.testBit_two_pow]
              by_cases eq : z=u
              · subst z; simp
              · simp [List.mem_cons,eq,Ne.symm eq]

#print axioms follow_sound
end PetersenFivePump


namespace PetersenFivePump

structure StripFragment where
  enter : Nat
  exit : Nat
  vertices : List Nat

def writes (p : Array Nat) (g : StripFragment) : Array Nat :=
  (p.set! g.enter g.exit).set! g.exit g.enter

def belongs (z : Nat) (log : List StripFragment) : Bool :=
  log.any (fun g => decide (z ∈ g.vertices))

def actualFragment (l mask : Nat) (a : Array Nat) (g : StripFragment) : Prop :=
  ∃ u tail,
    exitNbr l mask a g.enter = [u] ∧
    g.vertices = (2*l+g.enter)::u::tail ∧
    (u::tail).getLast? = some (2*l+g.exit) ∧
    g.vertices.Nodup ∧
    (u::tail).IsChain (fun x y => x<2*l ∧ y∈insideNbr l mask a x)

theorem trace_sound (l mask : Nat) (a : Array Nat) :
    ∀ fuel j seen (p q : Array Nat), trace l mask a fuel j seen p = some q →
      ∃ log : List StripFragment,
        q = log.foldl writes p ∧
        (∀ g∈log, actualFragment l mask a g) ∧
        (∀ g∈log, ∀ z∈g.vertices, seen.testBit z = false) ∧
        log.Pairwise (fun g h => ∀ z∈g.vertices, z∉h.vertices) ∧
        (∀ z<2*l, (seen.testBit z || belongs z log)=true) := by
  intro fuel
  induction fuel with
  | zero =>
    intro j seen p q h
    by_cases hs : (List.range (2*l)).all (fun u => seen.testBit u)=true
    · simp [trace,hs] at h
      subst q
      refine ⟨[],rfl,by simp,by simp,by simp,?_⟩
      intro z hz
      simpa [belongs] using List.all_eq_true.mp hs z (List.mem_range.mpr hz)
    · have hfalse : (List.range (2*l)).all (fun u => seen.testBit u)=false := by
        cases h : (List.range (2*l)).all (fun u => seen.testBit u) <;> simp_all
      simp [trace,hfalse] at h
  | succ f ih =>
    intro j seen p q h
    let first := 2*l+j
    cases fresh : seen.testBit first with
    | true =>
      have fresh' : seen.testBit (2*l+j)=true := fresh
      exact ih (j+1) seen p q (by simpa only [trace,fresh',ite_true] using h)
    | false =>
      have fresh' : seen.testBit (2*l+j)=false := fresh
      simp only [trace,fresh',Bool.false_eq_true,if_false] at h
      generalize entry : exitNbr l mask a j = xs at h
      cases xs with
      | nil => exact ih (j+1) seen p q h
      | cons u tailX =>
        cases tailX with
        | cons v vs => simp at h
        | nil =>
          simp only at h
          cases fl : follow l mask a (2*l+1) (2*l+j) u (seen+2^(2*l+j)) with
          | none => simp [fl] at h
          | some pair =>
            obtain ⟨dest,bits⟩ := pair
            obtain ⟨tail,last,len,nd,chain,absent,updated⟩ :=
              follow_sound l mask a (2*l+1) (2*l+j) u (seen+2^(2*l+j)) dest bits fl
            let g : StripFragment := ⟨j,dest,(2*l+j)::u::tail⟩
            obtain ⟨log,folded,acts,notOld,pairwise,coverage⟩ :=
              ih (j+1) bits (writes p g) q (by simpa only [fl,writes,g] using h)
            have miss : (2*l+j)∉u::tail := by
              intro hm
              have hz := absent _ hm
              rw [add_clear_bit _ _ fresh'] at hz
              simp at hz
            have grow : ∀ z, bits.testBit z=(seen.testBit z || decide (z∈g.vertices)) := by
              intro z
              rw [updated,add_clear_bit _ _ fresh',Nat.testBit_two_pow]
              by_cases eq : z=2*l+j
              · subst z; simp [g]
              · simp [g,List.mem_cons,eq,Ne.symm eq]
            have old g' (hg : g'∈log) z (hz : z∈g'.vertices) :
                seen.testBit z=false ∧ z∉g.vertices := by
              have oldBit := notOld g' hg z hz
              rw [grow] at oldBit
              simpa only [Bool.or_eq_false_iff,decide_eq_false_iff_not] using oldBit
            refine ⟨g::log,folded,?_,?_,?_,?_⟩
            · intro h hh
              rcases List.mem_cons.mp hh with rfl|hm
              · exact ⟨u,tail,entry,rfl,last,List.nodup_cons.mpr ⟨miss,nd⟩,chain⟩
              · exact acts h hm
            · intro h hh z hz
              rcases List.mem_cons.mp hh with rfl|hm
              · change z∈(2*l+j)::u::tail at hz
                rcases List.mem_cons.mp hz with rfl|hm
                · exact fresh'
                · have zOld := absent z hm
                  rw [add_clear_bit _ _ fresh'] at zOld
                  exact (Bool.or_eq_false_iff.mp zOld).1
              · exact (old h hm z hz).1
            · refine List.pairwise_cons.mpr ⟨?_,pairwise⟩
              intro h hh z zin zout
              exact (old h hh z zout).2 zin
            · intro z hz
              have hzC := coverage z hz
              rw [grow] at hzC
              simpa only [belongs,List.any_cons,Bool.or_assoc] using hzC

#print axioms trace_sound
end PetersenFivePump


namespace PetersenFivePump

/-- An accepted literal cover consists of vertex-disjoint strip paths,
covering all interior vertices, and the matching array is built by writing
the two directions of exactly these logged path-end pairs. -/
theorem literal_sound (l mask : Nat) (data : List Nat) (M : Array Nat)
    (h : literal l mask data = some M) :
    ∃ log : List StripFragment,
      M = log.foldl writes (Array.replicate 12 B) ∧
      (∀ g∈log, actualFragment l mask data.toArray g) ∧
      log.Pairwise (fun g h => ∀ z∈g.vertices, z∉h.vertices) ∧
      (∀ z<2*l, ∃ g∈log, z∈g.vertices) := by
  by_cases len : data.length≠l
  · simp [literal,len] at h
  by_cases bits : (data.all (fun b => decide (b<8))) = true
  · by_cases degrees : ((List.range (2*l)).all
        (fun u => decide ((insideNbr l mask data.toArray u).length=2))) = true
    · have tr : trace l mask data.toArray 12 0 0 (Array.replicate 12 B) = some M := by
        simpa [literal,len,bits,degrees] using h
      obtain ⟨log,folded,acts,_,disjoint,full⟩ := trace_sound l mask data.toArray 12 0 0 _ _ tr
      refine ⟨log,folded,acts,disjoint,?_⟩
      intro z hz
      have check : belongs z log = true := by simpa using full z hz
      unfold belongs at check
      simpa [List.any_eq_true] using check
    · have neg : ((List.range (2*l)).all
          (fun u => decide ((insideNbr l mask data.toArray u).length=2))) = false := by
        cases hx : ((List.range (2*l)).all
          (fun u => decide ((insideNbr l mask data.toArray u).length=2))) <;> simp_all
      simp [literal,len,bits,neg] at h
  · have neg : data.all (fun b => decide (b<8)) = false := by
      cases hx : data.all (fun b => decide (b<8)) <;> simp_all
    simp [literal,len,neg] at h

#print axioms literal_sound
end PetersenFivePump


namespace PetersenFivePump

theorem exitNbr_bounds {l mask j u : Nat} (hl : 5≤l) (h : u∈exitNbr l mask a j) :
    j<12 ∧ u<2*l := by
  unfold exitNbr at h
  repeat' split at h
  all_goals simp at h
  all_goals omega

theorem insideNbr_bounds {l mask u v : Nat} (hl : 5≤l) (hu : u<2*l)
    (h : v∈insideNbr l mask a u) :
    v<2*l+12 := by
  unfold insideNbr at h
  dsimp only at h
  split at h
  all_goals
    simp only [List.mem_append] at h
    rcases h with (h|h)|h
    all_goals repeat' split at h
    all_goals simp at h
    all_goals omega

#print axioms exitNbr_bounds
#print axioms insideNbr_bounds
end PetersenFivePump


namespace PetersenFivePump

theorem actualFragment_endpoints {l mask : Nat} {a : Array Nat} {g : StripFragment}
    (hl : 5≤l) (ok : actualFragment l mask a g) :
    g.enter<12 ∧ g.exit<12 ∧ g.enter≠g.exit ∧
    2*l+g.enter ∈ g.vertices ∧ 2*l+g.exit ∈ g.vertices := by
  obtain ⟨u,tail,henter,hlist,hexit,nd,chain⟩ := ok
  have hm : u∈exitNbr l mask a g.enter := by rw [henter]; simp
  obtain ⟨hb,hu⟩ := exitNbr_bounds (a:=a) hl hm
  have later : ∀ (x : Nat) (xs : List Nat), x<2*l+12 →
      (x::xs).IsChain (fun x y => x<2*l ∧ y∈insideNbr l mask a x) →
      ∀ y∈x::xs, y<2*l+12 := by
    intro x xs
    induction xs generalizing x with
    | nil => intro hx _ y hy; simpa using (List.mem_singleton.mp hy) ▸ hx
    | cons z zs ih =>
      intro hx hc y hy
      obtain ⟨edge,rest⟩ := List.isChain_cons_cons.mp hc
      rcases List.mem_cons.mp hy with rfl|hr
      · exact hx
      · exact ih z (insideNbr_bounds hl edge.1 edge.2) rest y hr
  have exmem := List.mem_of_getLast? hexit
  have exBound := later u tail (by omega) chain (2*l+g.exit) exmem
  have ne : g.enter≠g.exit := by
    intro eq
    rw [hlist] at nd
    exact (List.nodup_cons.mp nd).1 (by simpa [eq] using exmem)
  exact ⟨hb,by omega,ne,by simp [hlist],by simp [hlist,exmem]⟩

#print axioms actualFragment_endpoints
end PetersenFivePump


namespace PetersenFivePump

private theorem writes_size (p : Array Nat) (g : StripFragment) :
    (writes p g).size=p.size :=
  PetersenFiveMatching.place_size g.enter g.exit p

private theorem absent_read (log : List StripFragment) (p : Array Nat) (i : Nat) (hi : i<p.size)
    (bounds : ∀ g∈log, g.enter<p.size ∧ g.exit<p.size)
    (away : ∀ g∈log, g.enter≠i ∧ g.exit≠i) :
    (log.foldl writes p)[i]! = p[i]! := by
  induction log generalizing p with
  | nil => rfl
  | cons a as ih =>
    simp only [List.foldl_cons]
    have sizeEq := writes_size p a
    rw [ih (writes p a) (by simpa [sizeEq])]
    · obtain ⟨ea,eb⟩ := bounds a (by simp)
      obtain ⟨na,nb⟩ := away a (by simp)
      change (PetersenFiveMatching.place a.enter a.exit p)[i]! = _
      rw [PetersenFiveMatching.lookup_place ea eb hi,if_neg nb,if_neg na]
    · intro g hg
      simpa [sizeEq] using bounds g (List.mem_cons_of_mem _ hg)
    · intro g hg
      exact away g (List.mem_cons_of_mem _ hg)

private theorem endpoint_reads (log : List StripFragment) (p : Array Nat)
    (bounds : ∀ g∈log, g.enter<p.size ∧ g.exit<p.size ∧ g.enter≠g.exit)
    (separate : log.Pairwise (fun g h =>
      (h.enter≠g.enter ∧ h.exit≠g.enter) ∧ (h.enter≠g.exit ∧ h.exit≠g.exit)))
    (g : StripFragment) (hg : g∈log) :
    (log.foldl writes p)[g.enter]! = g.exit ∧
    (log.foldl writes p)[g.exit]! = g.enter := by
  induction log generalizing p with
  | nil => simp at hg
  | cons a as ih =>
    obtain ⟨gap,tailSep⟩ := List.pairwise_cons.mp separate
    simp only [List.foldl_cons]
    have sizeEq := writes_size p a
    have boundsTail : ∀ h∈as, h.enter<(writes p a).size ∧
        h.exit<(writes p a).size ∧ h.enter≠h.exit := by
      intro h hm
      simpa [sizeEq] using bounds h (List.mem_cons_of_mem _ hm)
    rcases List.mem_cons.mp hg with rfl|ht
    · obtain ⟨e,f,ne⟩ := bounds g (by simp)
      have se : g.enter<(writes p g).size := by simpa [sizeEq]
      have sf : g.exit<(writes p g).size := by simpa [sizeEq]
      have rest (h : StripFragment) (hh : h∈as) := And.intro (boundsTail h hh).1 (boundsTail h hh).2.1
      constructor
      · rw [absent_read as _ _ se rest (fun h hh => (gap h hh).1)]
        change (PetersenFiveMatching.place g.enter g.exit p)[g.enter]! = _
        simp [PetersenFiveMatching.lookup_place e f e,Ne.symm ne]
      · rw [absent_read as _ _ sf rest (fun h hh => (gap h hh).2)]
        change (PetersenFiveMatching.place g.enter g.exit p)[g.exit]! = _
        simp [PetersenFiveMatching.lookup_place e f f]
    · exact ih (writes p a) boundsTail tailSep ht

theorem literal_matching_paths (l mask : Nat) (word : List Nat) (M : Array Nat)
    (hl : 5≤l) (h : literal l mask word = some M) :
    ∃ log : List StripFragment,
      (∀ g∈log, actualFragment l mask word.toArray g ∧
        M[g.enter]! = g.exit ∧ M[g.exit]! = g.enter) ∧
      (∀ z<2*l, ∃ g∈log, z∈g.vertices) ∧
      (∀ i<12, M[i]!<12 ↔ ∃ g∈log, g.enter=i ∨ g.exit=i) ∧
      log.Pairwise (fun g h => ∀ z∈g.vertices, z∉h.vertices) := by
  obtain ⟨log,folded,acts,disjoint,full⟩ := literal_sound l mask word M h
  have props (g : StripFragment) (hg : g∈log) :=
    actualFragment_endpoints hl (acts g hg)
  let p := Array.replicate 12 B
  have sizeEq : p.size=12 := by simp [p]
  have bounds : ∀ g∈log, g.enter<p.size ∧ g.exit<p.size ∧ g.enter≠g.exit := by
    intro g hg
    obtain ⟨a,b,c,_,_⟩ := props g hg
    simpa only [sizeEq] using And.intro a (And.intro b c)
  have separate : log.Pairwise (fun g h =>
      (h.enter≠g.enter ∧ h.exit≠g.enter) ∧ (h.enter≠g.exit ∧ h.exit≠g.exit)) := by
    refine disjoint.imp_of_mem ?_
    intro g h hg hh sep
    obtain ⟨_,_,_,gv,gw⟩ := props g hg
    obtain ⟨_,_,_,hv,hw⟩ := props h hh
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
    · intro e; exact sep _ gv (by simpa [e] using hv)
    · intro e; exact sep _ gv (by simpa [e] using hw)
    · intro e; exact sep _ gw (by simpa [e] using hv)
    · intro e; exact sep _ gw (by simpa [e] using hw)
  have both (g : StripFragment) (hg : g∈log) :
      M[g.enter]! = g.exit ∧ M[g.exit]! = g.enter := by
    rw [folded]
    exact endpoint_reads log p bounds separate g hg
  refine ⟨log,fun g hg => ⟨acts g hg,both g hg⟩, full,?_,disjoint⟩
  intro i hi
  constructor
  · intro required
    by_contra noPath
    have away : ∀ g∈log, g.enter≠i ∧ g.exit≠i := by
      intro g hg
      exact ⟨fun e => noPath ⟨g,hg,Or.inl e⟩,fun e => noPath ⟨g,hg,Or.inr e⟩⟩
    have h0 : i<p.size := by simpa [sizeEq]
    have before : p[i]! = 12 := by
      simp [p, B, getElem!_pos, hi]
    have res : M[i]! = 12 := by
      rw [folded]
      exact (absent_read log p i h0 (fun g hg=>⟨(bounds g hg).1,(bounds g hg).2.1⟩) away).trans before
    omega
  · rintro ⟨g,hg,he|he⟩
    · rw [←he,(both g hg).1]
      exact (props g hg).2.1
    · rw [←he,(both g hg).2]
      exact (props g hg).1

#print axioms literal_matching_paths
end PetersenFivePump


namespace PetersenFivePump

/-- The finite certificate selects a real 35-column strip word. The
literal matching of that word either equals the old matching or has the
same ports and an explicitly verified route with the particular exterior. -/
theorem test_selects_replacement (mask spokes : Nat) (codes : List (List Nat))
    (oldWordBits : List Nat) (M E : Array Nat)
    (cert : test mask codes = true)
    (spokesBound : spokes<32)
    (wordEq : oldWord spokes 5 0 mask = some oldWordBits)
    (old : literal 5 mask oldWordBits = some M)
    (extMem : E ∈ perfect 7 (((List.range 12).filter (fun i => decide (M[i]!<B)))++[12,13])
      (Array.replicate 14 14))
    (oldJoins : joins M E 8 12 ((List.range 12).filter (fun i => decide (M[i]!<B))).length = true) :
    ∃ data∈codes, ∃ P, literal 35 mask data = some P ∧
      (P=M ∨ (sameSupport M P=true ∧ explicitRoute P E=true)) := by
  let rows := (codes.map (literal 35 mask)).filterMap id
  have oldTest : lifted M rows = true := by
    unfold test at cert
    simp only [Bool.and_eq_true] at cert
    have each := cert.2
    have h := List.all_eq_true.mp each spokes (List.mem_range.mpr spokesBound)
    simpa only [wordEq,Option.bind,old] using h
  have someRow {P : Array Nat} (hp : P∈rows) :
      ∃ data∈codes, literal 35 mask data = some P := by
    unfold rows at hp
    obtain ⟨row,hr,he⟩ := List.mem_filterMap.mp hp
    obtain ⟨data,hd,eq⟩ := List.mem_map.mp hr
    exact ⟨data,hd,eq.trans he⟩
  by_cases eq : rows.contains M=true
  · obtain ⟨data,hd,hM⟩ := someRow (List.contains_iff_mem.mp eq)
    exact ⟨data,hd,M,hM,Or.inl rfl⟩
  · have ne : rows.contains M=false := by
      cases h : rows.contains M <;> simp_all
    have ht : (perfect 7 (((List.range 12).filter (fun i => decide (M[i]!<B)))++[12,13])
          (Array.replicate 14 14)).all
        (fun X => !(joins M X 8 12 ((List.range 12).filter (fun i => decide (M[i]!<B))).length) ||
          rows.any (fun z => sameSupport M z && explicitRoute z X)) = true := by
      simpa only [lifted,ne,ite_false,Bool.false_eq_true] using oldTest
    have hx := List.all_eq_true.mp ht E extMem
    have hr : rows.any (fun z => sameSupport M z && explicitRoute z E) = true := by
      simpa [oldJoins] using hx
    obtain ⟨P,hP,pOk⟩ := List.any_eq_true.mp hr
    obtain ⟨data,hd,hLit⟩ := someRow hP
    simp only [Bool.and_eq_true] at pOk
    exact ⟨data,hd,P,hLit,Or.inr pOk⟩

theorem sameSupport_iff_supported {M P : Array Nat} (h : sameSupport M P=true) (i : Nat) :
    supported M i ↔ supported P i := by
  by_cases hi : i<12
  · have eq : (M[i]!<B ↔ P[i]!<B) := by
      unfold sameSupport at h
      exact decide_eq_true_eq.mp (List.all_eq_true.mp h i (List.mem_range.mpr hi))
    simpa [supported,hi,show i≠12 by omega,show i≠13 by omega,B] using eq
  · simp [supported,hi]

#print axioms test_selects_replacement
#print axioms sameSupport_iff_supported
end PetersenFivePump


namespace PetersenFivePump

/-- Once the smaller Hamilton path has supplied its actual cut matchings,
the checked local hypothesis delivers vertex-disjoint concrete replacement
paths, covering the long strip and maintaining the global port route. -/
theorem local_paths_replacement (mask spokes : Nat) (codes : List (List Nat))
    (oldBits : List Nat) (M E : Array Nat)
    (cert : test mask codes = true) (spokesBound : spokes<32)
    (wordEq : oldWord spokes 5 0 mask = some oldBits)
    (old : literal 5 mask oldBits = some M)
    (extMem : E ∈ perfect 7 (((List.range 12).filter (fun i => decide (M[i]!<B)))++[12,13])
      (Array.replicate 14 14))
    (oldJoins : joins M E 8 12 ((List.range 12).filter (fun i => decide (M[i]!<B))).length = true)
    (oldRoute : explicitRoute M E=true) :
    ∃ data∈codes, ∃ (P : Array Nat) (log : List StripFragment),
      literal 35 mask data = some P ∧
      (∀ i, supported M i ↔ supported P i) ∧
      explicitRoute P E=true ∧
      (∀ g∈log, actualFragment 35 mask data.toArray g ∧
        P[g.enter]! = g.exit ∧ P[g.exit]! = g.enter) ∧
      (∀ z<70, ∃ g∈log, z∈g.vertices) ∧
      (∀ i<12, P[i]!<12 ↔ ∃ g∈log, g.enter=i ∨ g.exit=i) ∧
      log.Pairwise (fun g h => ∀ z∈g.vertices, z∉h.vertices) := by
  obtain ⟨data,hdata,P,hP,compat⟩ :=
    test_selects_replacement mask spokes codes oldBits M E cert spokesBound wordEq old extMem oldJoins
  obtain ⟨log,acts,covered,ports,disjoint⟩ := literal_matching_paths 35 mask data P (by decide) hP
  have sound : (∀ i, supported M i ↔ supported P i) ∧ explicitRoute P E=true := by
    rcases compat with rfl | ⟨s,r⟩
    · exact ⟨fun _ => Iff.rfl,oldRoute⟩
    · exact ⟨sameSupport_iff_supported s,r⟩
  exact ⟨data,hdata,P,log,hP,sound.1,sound.2,acts,covered,ports,disjoint⟩

#print axioms local_paths_replacement
end PetersenFivePump

namespace PetersenFivePump

def zipper (v : Nat) : List (Nat×Nat) → List Nat
  | [] => [v,13]
  | (a,b)::rest => v::a::zipper b rest

def exteriorSuccessors (E : Array Nat) (v : Nat) : List (Nat×Nat) → Prop
  | [] => E[v]! = 13
  | (a,b)::rest => E[v]! = a ∧ exteriorSuccessors E b rest

def interiorPairs (M : Array Nat) (pairs : List (Nat×Nat)) : Prop :=
  ∀ e∈pairs, e.1<12 ∧ e.2<12 ∧ M[e.1]! = e.2

private theorem zipper_head (v : Nat) (pairs : List (Nat×Nat)) :
    (zipper v pairs).head?=some v := by
  cases pairs <;> rfl

private theorem zipper_last (v : Nat) (pairs : List (Nat×Nat)) :
    (zipper v pairs).getLast?=some 13 := by
  induction pairs generalizing v with
  | nil => rfl
  | cons g gs ih =>
    obtain ⟨a,b⟩ := g
    cases gs with
    | nil => simp [zipper]
    | cons h hs => simpa only [zipper,List.getLast?_cons_cons] using ih b

theorem route_of_ordered_cut (M E : Array Nat) (pairs : List (Nat×Nat)) (v fuel : Nat)
    (hf : pairs.length < fuel) (mid : interiorPairs M pairs)
    (ext : exteriorSuccessors E v pairs) :
    route M E fuel v = zipper v pairs := by
  induction pairs generalizing v fuel with
  | nil =>
    cases fuel with
    | zero => simp at hf
    | succ f =>
      change E[v]! = 13 at ext
      simp [route,zipper,ext]
  | cons g rest ih =>
    obtain ⟨a,b⟩ := g
    cases fuel with
    | zero => simp at hf
    | succ f =>
      obtain ⟨ha,hb,hm⟩ := mid (a,b) (by simp)
      have sub : interiorPairs M rest := fun e he => mid e (List.mem_cons_of_mem _ he)
      change E[v]! = a ∧ exteriorSuccessors E b rest at ext
      simp only [route,ext.1,show a≠13 by omega,ite_false,hm,zipper]
      rw [ih b f (by simpa using hf) sub ext.2]

theorem joins_of_ordered_cut (M E : Array Nat) (pairs : List (Nat×Nat)) (v fuel : Nat)
    (hf : pairs.length < fuel) (mid : interiorPairs M pairs)
    (ext : exteriorSuccessors E v pairs) :
    joins M E fuel v (2*pairs.length)=true := by
  induction pairs generalizing v fuel with
  | nil =>
    cases fuel with
    | zero => simp at hf
    | succ f =>
      change E[v]! = 13 at ext
      simp [joins, ext]
  | cons g rest ih =>
    obtain ⟨a,b⟩ := g
    cases fuel with
    | zero => simp at hf
    | succ f =>
      obtain ⟨ha,hb,hm⟩ := mid (a,b) (by simp)
      have sub : interiorPairs M rest := fun e he => mid e (List.mem_cons_of_mem _ he)
      change E[v]! = a ∧ exteriorSuccessors E b rest at ext
      simp only [joins,ext.1,show a≠13 by omega,show ¬12≤a by omega,
        show ¬12≤b by omega,hm,ite_false,List.length_cons,B]
      have e : 2*(rest.length+1)-2=2*rest.length := by omega
      rw [e]
      exact ih b f (by simpa using hf) sub ext.2

private theorem ordered_steps (M E : Array Nat) (pairs : List (Nat×Nat)) (v : Nat) (hv:v<14)
    (mid : interiorPairs M pairs) (ext : exteriorSuccessors E v pairs) :
    steps M E (zipper v pairs)=true := by
  induction pairs generalizing v with
  | nil =>
    change E[v]! = 13 at ext
    simp [zipper,steps,edgeTest,hv,ext]
  | cons g rest ih =>
    obtain ⟨a,b⟩ := g
    obtain ⟨ha,hb,hm⟩ := mid (a,b) (by simp)
    have sub : interiorPairs M rest := fun e he => mid e (List.mem_cons_of_mem _ he)
    change E[v]! = a ∧ exteriorSuccessors E b rest at ext
    have ok : steps M E (zipper b rest)=true := ih b (by omega) sub ext.2
    cases rest <;>
      simpa [zipper,steps,edgeTest,hv,ha,hb,hm,ext.1] using ok

theorem explicit_of_ordered_cut (M E : Array Nat) (pairs : List (Nat×Nat))
    (hf : pairs.length < 8) (mid : interiorPairs M pairs) (ext : exteriorSuccessors E 12 pairs)
    (covers : ∀ z, supported M z → z∈zipper 12 pairs) :
    explicitRoute M E=true := by
  unfold explicitRoute
  rw [route_of_ordered_cut M E pairs 12 8 hf mid ext]
  simp only [Bool.and_eq_true,decide_eq_true_eq,zipper_head,zipper_last]
  refine ⟨⟨⟨by trivial,by trivial⟩, ordered_steps M E pairs 12 (by decide) mid ext⟩,?_⟩
  apply List.all_eq_true.mpr
  intro z hz
  by_cases h : supported M z
  · simpa [h] using covers z h
  · simp [h]

#print axioms route_of_ordered_cut
#print axioms joins_of_ordered_cut
#print axioms explicit_of_ordered_cut
end PetersenFivePump
