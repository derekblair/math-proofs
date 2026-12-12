import SingletonChain
import DensePortCycle

namespace StrongCliqueWeighted
variable {V : Type*} [DecidableEq V]

theorem endword_lift (G : SimpleGraph V) (I : Finset V) :
    ∀ (P : List (List V)), P.flatten.Nodup →
      (∀ p ∈ P, AnchoredBlock G.Adj I p ∧ 2 ≤ p.length) →
      ∃ W : List (EndWord G I), W.map EndWord.word = P := by
  intro P
  induction P with
  | nil => intro _ _; exact ⟨[],rfl⟩
  | cons p P ih =>
    intro hN hA
    have hN' : (p++P.flatten).Nodup := hN
    obtain ⟨hA',hL⟩ := hA p (by simp)
    obtain ⟨W,hW⟩ := ih (List.nodup_append.mp hN').2.1
      (fun w hw ↦ hA w (List.mem_cons_of_mem _ hw))
    let a := p.head hA'.1
    let b := p.getLast hA'.1
    have ha : p.head? = some a := List.head?_eq_some_head hA'.1
    have hb : p.getLast? = some b := List.getLast?_eq_some_getLast hA'.1
    let u : EndWord G I := ⟨a,b,p,hA'.2.2.1 a (by rw [ha]; rfl),
      hA'.2.2.2 b (by rw [hb]; rfl),
      PathDensity.ends_ne_of_nodup_length (List.nodup_append.mp hN').1 hL ha hb,
      ha,hb,hA'.2.1⟩
    exact ⟨u::W,by change p::W.map EndWord.word = p::P; rw [hW]⟩

/-- Applies singleton chaining after reserving two root slots per
nonempty port path and omitting exactly j spare roots. -/
theorem singleton_cycle_after_port_padding (G : SimpleGraph V) [DecidableRel G.Adj]
    (I : Finset V) (D m j : ℕ)
    (hcap : ∀ a ∈ I, (I.filter (fun b ↦ b ≠ a ∧ ¬G.Adj a b)).card ≤ D)
    (hPos : 0 < m) (hC : 2*D+3*m+j ≤ I.card)
    (P : List (List V)) (hA : ∀ p ∈ P, AnchoredBlock G.Adj I p)
    (hN : P.flatten.Nodup) (hL : P.length=m) (hPL : P.flatten.length=5*m)
    (hF : (P.flatten.toFinset ∩ I).card=2*m)
    (hNL : ∀ p ∈ P, 2 ≤ p.length) :
    ∃ a : V, ∃ c : G.Walk a a, c.IsCycle ∧ c.length=I.card-j+3*m := by
  classical
  let Q := I \ P.flatten.toFinset
  have hQ : Q.card+2*m = I.card := by
    have hh := Finset.card_sdiff_add_card_inter I P.flatten.toFinset
    rw [Finset.inter_comm,hF] at hh
    exact hh
  obtain ⟨U,hU,hUC⟩ := Finset.exists_subset_card_eq
    (show I.card-2*m-j ≤ Q.card by omega)
  obtain ⟨W,hW⟩ := endword_lift G I P hN (fun p hp ↦ ⟨hA p hp,hNL p hp⟩)
  cases W with
  | nil => simp at hW; subst P; simp at hL; omega
  | cons u t =>
    have ht : t.length+1=m := by
      have h := congrArg List.length hW
      simpa [hL] using h
    have hDis : ∀ a ∈ ((u::t).map EndWord.word).flatten, a ∉ U := by
      intro a ha hu
      rw [hW] at ha
      exact (Finset.mem_sdiff.mp (hU hu)).2 (List.mem_toFinset.mpr ha)
    obtain ⟨c,hcyc,hLen⟩ := singleton_chain_cycle G I U (hU.trans Finset.sdiff_subset)
      D hcap u t (by omega) (hW.symm ▸ hN) hDis
    rw [hW,hPL,hUC] at hLen
    exact ⟨u.first,c,hcyc,by omega⟩

/-- Singleton reservoirs plus m rich ports force a prescribed-length
cycle, without requiring the chosen pairs of roots to be adjacent. -/
theorem singleton_cycle_from_rich_ports (G : SimpleGraph V) [DecidableRel G.Adj]
    (I M R : Finset V) (mate : V → V)
    (hIM : Disjoint I M) (hIR : Disjoint I R) (hMR : Disjoint M R)
    (hm : ∀ a ∈ I, mate a ∈ M)
    (hi : ∀ a ∈ I, ∀ b ∈ I, mate a = mate b → a = b)
    (he : ∀ a ∈ I, G.Adj a (mate a))
    (D j : ℕ)
    (hcap : ∀ a ∈ I, (I.filter (fun b ↦ b ≠ a ∧ ¬G.Adj a b)).card ≤ D)
    (ports : List V) (hpn : ports.Nodup) (hpR : ∀ p ∈ ports, p ∈ R)
    (pool : V → Finset V)
    (hpool : ∀ p ∈ ports, ∀ a ∈ pool p, a ∈ I ∧ G.Adj (mate a) p)
    (hs : ∀ p ∈ ports, 2*ports.length ≤ (pool p).card)
    (hPos : 0 < ports.length) (hC : 2*D+3*ports.length+j ≤ I.card) :
    ∃ a : V, ∃ c : G.Walk a a, c.IsCycle ∧ c.length=I.card-j+3*ports.length := by
  obtain ⟨w,hw,hcontact,hn,_⟩ := fresh_pool_pairs pool ports ∅ (by intro p hp; simpa using hs p hp)
  have hh : ∀ x ∈ w, x.1 ∈ I ∧ x.2.2 ∈ I ∧ x.2.1 ∈ R ∧
      G.Adj (mate x.1) x.2.1 ∧ G.Adj (mate x.2.2) x.2.1 := by
    intro x hx
    have hp : x.2.1 ∈ ports := hw ▸ List.mem_map.mpr ⟨x,hx,rfl⟩
    obtain ⟨ha,hb⟩ := hcontact x hx
    obtain ⟨haL,haG⟩ := hpool _ hp _ ha
    obtain ⟨hbL,hbG⟩ := hpool _ hp _ hb
    exact ⟨haL,hbL,hpR _ hp,haG,hbG⟩
  have hh' : ∀ x ∈ w, x.1 ∈ I ∧ x.2.2 ∈ I ∧ x.2.1 ∈ R := by
    intro x hx
    obtain ⟨ha,hb,hr,_,_⟩ := hh x hx
    exact ⟨ha,hb,hr⟩
  obtain ⟨hA,hN,hL⟩ := rich_port_block_pack G I M R mate hIM hIR hMR hm hi he w
    (hw.symm ▸ hpn) hn hh
  have hwL : w.length = ports.length := by simpa using congrArg List.length hw
  have hF := rich_port_root_card I M R mate hIM hIR hm w hh' hn
  rw [hwL] at hF hL
  apply singleton_cycle_after_port_padding G I D ports.length j hcap hPos hC
    (w.map (richPortWord mate)) hA hN (by simpa using hwL) hL hF
  intro p hp
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp hp
  simp [richPortWord]

#print axioms singleton_cycle_after_port_padding
#print axioms singleton_cycle_from_rich_ports
end StrongCliqueWeighted
