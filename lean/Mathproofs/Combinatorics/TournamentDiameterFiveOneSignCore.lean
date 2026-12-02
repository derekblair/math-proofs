import Mathproofs.Combinatorics.TournamentDiameterFourExtremeLarge
import Mathproofs.Combinatorics.TournamentDiameterFourReversal

/-! An actual one-sign, two-center core at the sharp doubled leaf threshold. -/
namespace Sumner.DiameterFive

open scoped BigOperators
open Sumner.MedianOrders (Tournament inPool outPool)
open Sumner.StarForest (pool_degree_partition pool_doubled_degree_sum exists_in_degree_of_twice)
open Sumner.DiameterFour (oppositeArc oppositeArc_decidable oppositeTournament)
open Sumner.SignedWing (AttachmentWitness WingVertex WingArc)

variable {V : Type*} [DecidableEq V]
variable (A : V → V → Prop) [DecidableRel A]

/-- Equality in the degree sum of an even tournament with a unique
    vertex of indegree at least half its order. -/
theorem unique_high_indegree (T : Tournament A) (host : Finset V) (r : ℕ)
    (hr : 0 < r) (size : host.card=2*r) (d : V) (hd : d ∈ host)
    (rest : ∀ z ∈ host, z ≠ d → (inPool A host z).card < r) :
    (inPool A host d).card = 2*r-1 ∧
      (∀ z ∈ host, z ≠ d → (inPool A host z).card = r-1) := by
  let deg (z : V) := (inPool A host z).card
  let M := 2*r-1
  let U := host.erase d
  have cU : U.card = M := by
    change (host.erase d).card = 2*r-1
    rw [Finset.card_erase_of_mem hd,size]
  have bounds (z : V) (hz : z ∈ U) : deg z ≤ r-1 := by
    have hh := Finset.mem_erase.mp hz
    have h := rest z hh.2 hh.1
    change deg z < r at h
    omega
  have cap : (∑ z ∈ U, deg z) ≤ ∑ _z ∈ U, (r-1) := Finset.sum_le_sum bounds
  have constant : (∑ _z ∈ U, (r-1)) = M*(r-1) := by
    simp [cU,Nat.mul_comm]
  rw [constant] at cap
  have ds := pool_degree_partition A T host hd
  have dCap : deg d ≤ M := by
    rw [size] at ds
    change deg d + (outPool A host d).card = M at ds
    omega
  have id := pool_doubled_degree_sum A T host
  rw [size] at id
  have add := Finset.sum_erase_add host deg hd
  change (∑ z ∈ U, deg z) + deg d = ∑ z ∈ host, deg z at add
  change 2*(∑ z ∈ host, deg z) = (2*r)*M at id
  rw [← add] at id
  have sat : 2*(M*(r-1)+M) = (2*r)*M := by
    have h : r-1+1 = r := by omega
    calc
      _ = (2*(r-1+1))*M := by ring
      _ = _ := by rw [h]
  have dEq : deg d = M := by omega
  have sEq : (∑ z ∈ U, deg z) = M*(r-1) := by omega
  constructor
  · exact dEq
  · intro z hz hn
    have hzU : z ∈ U := Finset.mem_erase.mpr ⟨hn,hz⟩
    change deg z = r-1
    by_contra neq
    have lt : deg z < r-1 := by have hh := bounds z hzU; omega
    have slt : (∑ z ∈ U, deg z) < ∑ _z ∈ U, (r-1) :=
      Finset.sum_lt_sum bounds ⟨z,hzU,lt⟩
    omega

/-- Actual eligible incoming Hall pools around a directed pair.
    All sizes are measured in the original host. -/
theorem incoming_core_pair (T : Tournament A) (host : Finset V)
    (a b r : ℕ) (hr : 2 ≤ r) (size : host.card = 2*r)
    (ha : a+1 ≤ r) (hb : b+1 ≤ r) (ht : a+b ≤ r) :
    ∃ c ∈ host, ∃ d ∈ host, A c d ∧
      a ≤ (inPool A host c).card ∧
      b ≤ ((inPool A host d).erase c).card ∧
      a+b ≤ (inPool A host c ∪ (inPool A host d).erase c).card := by
  have hR : 0 < r := by omega
  obtain ⟨d,hd,hdHigh⟩ := exists_in_degree_of_twice A T host r hR (by omega)
  have two (p q : V) (hp : p ∈ host) (hq : q ∈ host)
      (hEdge : A p q) (h₁ : r ≤ (inPool A host p).card)
      (h₂ : r ≤ (inPool A host q).card) :
      ∃ c ∈ host, ∃ d ∈ host, A c d ∧
        a ≤ (inPool A host c).card ∧
        b ≤ ((inPool A host d).erase c).card ∧
        a+b ≤ (inPool A host c ∪ (inPool A host d).erase c).card := by
    refine ⟨p,hp,q,hq,hEdge,by omega,?_,?_⟩
    · have hm : p ∈ inPool A host q := Finset.mem_filter.mpr ⟨hp,hEdge⟩
      rw [Finset.card_erase_of_mem hm]
      omega
    · exact ht.trans (h₁.trans (Finset.card_le_card
        (fun z hz => Finset.mem_union.mpr (Or.inl hz))))
  by_cases more : ∃ c ∈ host, c ≠ d ∧ r ≤ (inPool A host c).card
  · obtain ⟨c,hc,hne,hcHigh⟩ := more
    rcases T.complete hne with he | he
    · exact two c d hc hd he hcHigh hdHigh
    · exact two d c hd hc he hdHigh hcHigh
  · have allLow (z : V) (hz : z ∈ host) (hn : z ≠ d) :
        (inPool A host z).card < r := by
      by_contra hh
      exact more ⟨z,hz,hn,by omega⟩
    obtain ⟨dEq,otherEq⟩ := unique_high_indegree A T host r hR size d hd allLow
    have nonempty : (host.erase d).Nonempty := by
      apply Finset.card_pos.mp
      rw [Finset.card_erase_of_mem hd,size]
      omega
    obtain ⟨c,hc⟩ := nonempty
    have hcm := Finset.mem_erase.mp hc
    have he : A c d := by
      rcases T.complete hcm.1 with he | he
      · exact he
      · have hD := pool_degree_partition A T host hd
        rw [dEq,size] at hD
        have hpos : 0 < (outPool A host d).card :=
          Finset.card_pos.mpr ⟨c,Finset.mem_filter.mpr ⟨hcm.2,he⟩⟩
        omega
    have hCD : c ∈ inPool A host d := Finset.mem_filter.mpr ⟨hcm.2,he⟩
    have cEq := otherEq c hcm.2 hcm.1
    have dAvail : ((inPool A host d).erase c).card = 2*r-2 := by
      rw [Finset.card_erase_of_mem hCD,dEq]
      omega
    refine ⟨c,hcm.2,d,hd,he,by omega,by omega,?_⟩
    have sub : (inPool A host d).erase c ⊆
        inPool A host c ∪ (inPool A host d).erase c :=
      fun z hz => Finset.mem_union.mpr (Or.inr hz)
    have hc := Finset.card_le_card sub
    omega

private theorem two_pool_hall (P Q : Finset V) (a b : ℕ)
    (ha : a ≤ P.card) (hb : b ≤ Q.card) (hab : a + b ≤ (P ∪ Q).card) :
    ∃ P' Q' : Finset V, P' ⊆ P ∧ Q' ⊆ Q ∧ P'.card = a ∧
      Q'.card = b ∧ Disjoint P' Q' := by
  let D := P \ Q
  have hD : D ⊆ P := by
    intro x hx
    exact (Finset.mem_sdiff.mp hx).1
  have hun : D.card + Q.card = (P ∪ Q).card :=
    Finset.card_sdiff_add_card P Q
  by_cases hbig : a ≤ D.card
  · obtain ⟨P', hP', hPc⟩ := Finset.exists_subset_card_eq hbig
    obtain ⟨Q', hQ', hQc⟩ := Finset.exists_subset_card_eq hb
    refine ⟨P', Q', hP'.trans hD, hQ', hPc, hQc, Finset.disjoint_left.mpr ?_⟩
    intro x hx hy
    exact (Finset.mem_sdiff.mp (hP' hx)).2 (hQ' hy)
  · obtain ⟨P', hDP, hPP, hPc⟩ :=
      Finset.exists_subsuperset_card_eq hD (by omega : D.card ≤ a) ha
    have hdP : P' \ Q = D := by
      ext x
      constructor
      · intro hx
        exact Finset.mem_sdiff.mpr ⟨hPP (Finset.mem_sdiff.mp hx).1,
          (Finset.mem_sdiff.mp hx).2⟩
      · intro hx
        exact Finset.mem_sdiff.mpr ⟨hDP hx, (Finset.mem_sdiff.mp hx).2⟩
    have hcount : (Q \ P').card + a = D.card + Q.card := by
      calc
        _ = (Q ∪ P').card := by rw [← hPc]; exact Finset.card_sdiff_add_card Q P'
        _ = (P' ∪ Q).card := by rw [Finset.union_comm]
        _ = _ := by rw [← hdP]; exact (Finset.card_sdiff_add_card P' Q).symm
    have hsub : b ≤ (Q \ P').card := by omega
    obtain ⟨Q', hQ', hQc⟩ := Finset.exists_subset_card_eq hsub
    refine ⟨P', Q', hPP, ?_, hPc, hQc, Finset.disjoint_left.mpr ?_⟩
    · intro x hx
      exact (Finset.mem_sdiff.mp (hQ' hx)).1
    · intro x hx hy
      exact (Finset.mem_sdiff.mp (hQ' hy)).2 hx



abbrev TwoCenterArc : Bool → Bool → Prop := fun p q => p = false ∧ q = true

def twoDemand (a b : ℕ) (k : Bool) : ℕ := if k then b else a

def tcIn (outgoing : Bool) (a b : ℕ) (k : Bool) : ℕ :=
  if outgoing then 0 else twoDemand a b k

def tcOut (outgoing : Bool) (a b : ℕ) (k : Bool) : ℕ :=
  if outgoing then twoDemand a b k else 0

/-- The constructed roots and their two concrete disjoint leaf sets. -/
structure TwoCenterSeats (A : V → V → Prop) (host : Finset V) (outgoing : Bool)
    (a b : ℕ) where
  c : V
  d : V
  cHost : c ∈ host
  dHost : d ∈ host
  arc : A c d
  P : Finset V
  Q : Finset V
  cP : P.card = a
  cQ : Q.card = b
  disjoint : Disjoint P Q
  pInfo : ∀ z ∈ P, z ∈ host ∧ z ≠ c ∧ z ≠ d ∧ (if outgoing then A c z else A z c)
  qInfo : ∀ z ∈ Q, z ∈ host ∧ z ≠ c ∧ z ≠ d ∧ (if outgoing then A d z else A z d)

theorem incoming_core_seats (T : Tournament A) (host : Finset V) (a b r : ℕ)
    (hr : 2 ≤ r) (size : host.card = 2*r)
    (ha : a+1 ≤ r) (hb : b+1 ≤ r) (ht : a+b ≤ r) :
    Nonempty (TwoCenterSeats A host false a b) := by
  obtain ⟨c,hc,d,hd,he,hp,hq,hu⟩ := incoming_core_pair A T host a b r hr size ha hb ht
  obtain ⟨P,Q,hP,hQ,cP,cQ,dis⟩ := two_pool_hall
    (inPool A host c) ((inPool A host d).erase c) a b hp hq hu
  refine ⟨⟨c,d,hc,hd,he,P,Q,cP,cQ,dis,?_,?_⟩⟩
  · intro z hz
    have hh := Finset.mem_filter.mp (hP hz)
    exact ⟨hh.1,(fun e => T.irrefl c (e ▸ hh.2)),(fun e => T.asymm he (e ▸ hh.2)),hh.2⟩
  · intro z hz
    have hh := Finset.mem_erase.mp (hQ hz)
    have hf := Finset.mem_filter.mp hh.2
    exact ⟨hf.1,hh.1,(fun e => T.irrefl d (e ▸ hf.2)),hf.2⟩

/-- Reverse the host and exchange the two labels, keeping c→d in
    the original tournament and turning entering leaves into outgoing. -/
theorem outgoing_core_seats (T : Tournament A) (host : Finset V) (a b r : ℕ)
    (hr : 2 ≤ r) (size : host.card = 2*r)
    (ha : a+1 ≤ r) (hb : b+1 ≤ r) (ht : a+b ≤ r) :
    Nonempty (TwoCenterSeats A host true a b) := by
  let B := oppositeArc A
  letI : DecidableRel B := oppositeArc_decidable A
  have TB : Tournament B := oppositeTournament T
  obtain ⟨W⟩ := incoming_core_seats B TB host b a r hr size hb ha (by omega)
  refine ⟨⟨W.d,W.c,W.dHost,W.cHost,W.arc,W.Q,W.P,W.cQ,W.cP,W.disjoint.symm,?_,?_⟩⟩
  · intro z hz
    have h := W.qInfo z hz
    exact ⟨h.1,h.2.2.1,h.2.1,h.2.2.2⟩
  · intro z hz
    have h := W.pInfo z hz
    exact ⟨h.1,h.2.2.1,h.2.1,h.2.2.2⟩

/-- The grouped two-center witness gives one real indexed injection
    preserving the central arc and every prescribed leaf arc. -/
theorem TwoCenterSeats.embedding (T : Tournament A) {host : Finset V}
    {outgoing : Bool} {a b : ℕ} (W : TwoCenterSeats A host outgoing a b) :
    ∃ f : WingVertex (tcIn outgoing a b) (tcOut outgoing a b) ↪ ↥host,
      ∀ p q, WingArc TwoCenterArc (tcIn outgoing a b) (tcOut outgoing a b) p q →
        A (f p).val (f q).val := by
  have cd : W.c ≠ W.d := fun he => T.irrefl W.d (he ▸ W.arc)
  let g : Bool → V := fun k => if k then W.d else W.c
  have gi : Function.Injective g := by
    intro p q h
    cases p <;> cases q
    · rfl
    · exact (cd h).elim
    · exact (cd h.symm).elim
    · rfl
  let e : Bool ↪ V := ⟨g,gi⟩
  let sets : Bool → Finset V := fun k => if k then W.Q else W.P
  have ds : Pairwise (fun j k => Disjoint (sets j) (sets k)) := by
    intro j k hn
    cases j <;> cases k
    · exact (hn rfl).elim
    · exact W.disjoint
    · exact W.disjoint.symm
    · exact (hn rfl).elim
  have hostG (k : Bool) : e k ∈ host := by
    cases k
    · exact W.cHost
    · exact W.dHost
  have arcs (u v : Bool) (h : TwoCenterArc u v) : A (e u) (e v) := by
    obtain ⟨rfl,rfl⟩ := h
    exact W.arc
  have count (k : Bool) : (sets k).card = twoDemand a b k := by
    cases k
    · exact W.cP
    · exact W.cQ
  have info (k : Bool) (z : V) (h : z ∈ sets k) :
      z ∈ host ∧ z ≠ W.c ∧ z ≠ W.d ∧ (if outgoing then A (e k) z else A z (e k)) := by
    cases k
    · exact W.pInfo z h
    · exact W.qInfo z h
  have fresh (j k : Bool) : e j ∉ sets k := by
    intro hh
    have H := info k (e j) hh
    cases j
    · exact H.2.1 rfl
    · exact H.2.2.1 rfl
  cases outgoing
  · have F : AttachmentWitness A TwoCenterArc host (tcIn false a b) (tcOut false a b) :=
      ⟨e,sets,(fun _ => ∅),hostG,arcs,count,(fun _ => rfl),
        (fun j z h => ⟨(info j z h).1,(info j z h).2.2.2⟩),
        (by intro j z h; simp at h),ds,(by simp [Pairwise]),
        (by intros; simp),fresh,(by intros; simp)⟩
    exact F.toEmbedding
  · have F : AttachmentWitness A TwoCenterArc host (tcIn true a b) (tcOut true a b) :=
      ⟨e,(fun _ => ∅),sets,hostG,arcs,(fun _ => rfl),count,
        (by intro j z h; simp at h),
        (fun j z h => ⟨(info j z h).1,(info j z h).2.2.2⟩),
        (by simp [Pairwise]),ds,(by intros; simp),(by intros; simp),fresh⟩
    exact F.toEmbedding

/-- Every positive split of K leaves embeds in an actual 2K-seat host. -/
theorem one_sign_core_split (T : Tournament A) (host : Finset V)
    (outgoing : Bool) (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (size : host.card = 2*(a+b)) :
    ∃ f : WingVertex (tcIn outgoing a b) (tcOut outgoing a b) ↪ ↥host,
      ∀ p q, WingArc TwoCenterArc (tcIn outgoing a b) (tcOut outgoing a b) p q →
        A (f p).val (f q).val := by
  cases outgoing
  · obtain ⟨W⟩ := incoming_core_seats A T host a b (a+b)
      (by omega) size (by omega) (by omega) le_rfl
    exact TwoCenterSeats.embedding A T W
  · obtain ⟨W⟩ := outgoing_core_seats A T host a b (a+b)
      (by omega) size (by omega) (by omega) le_rfl
    exact TwoCenterSeats.embedding A T W

/-- Every split, including empty bundles, embeds in 2K+2 seats when
    K≥1. The central arc is still prescribed in the original direction. -/
theorem one_sign_core_all_splits (T : Tournament A) (host : Finset V)
    (outgoing : Bool) (a b : ℕ) (positive : 0 < a+b)
    (size : host.card = 2*(a+b)+2) :
    ∃ f : WingVertex (tcIn outgoing a b) (tcOut outgoing a b) ↪ ↥host,
      ∀ p q, WingArc TwoCenterArc (tcIn outgoing a b) (tcOut outgoing a b) p q →
        A (f p).val (f q).val := by
  have sz : host.card = 2*(a+b+1) := by omega
  cases outgoing
  · obtain ⟨W⟩ := incoming_core_seats A T host a b (a+b+1)
      (by omega) sz (by omega) (by omega) (by omega)
    exact TwoCenterSeats.embedding A T W
  · obtain ⟨W⟩ := outgoing_core_seats A T host a b (a+b+1)
      (by omega) sz (by omega) (by omega) (by omega)
    exact TwoCenterSeats.embedding A T W

#print axioms Sumner.DiameterFive.unique_high_indegree
#print axioms Sumner.DiameterFive.incoming_core_pair
#print axioms Sumner.DiameterFive.incoming_core_seats
#print axioms Sumner.DiameterFive.outgoing_core_seats
#print axioms Sumner.DiameterFive.TwoCenterSeats.embedding
#print axioms Sumner.DiameterFive.one_sign_core_split
#print axioms Sumner.DiameterFive.one_sign_core_all_splits

end Sumner.DiameterFive
