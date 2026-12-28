import URMRibbonPrice

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon
open URMTreewidth Forest Forest.Stream Linker Linker.Allocation.Growth
open Memory.Frame (marks)

theorem extend {k t L a b c m : ℕ} {α : Type} (two : 2 ≤ L) (B : ℕ)
    (x : Allocation.Run m) (n g : ℕ) (s : Dense.Streams m) (sel : Bus (m+1))
    (marker move : ℕ) (select : Maps m → Measured α) (space : bankSize n m ≤ L)
    (old : a+(b+(c+invoice x n g s sel marker move select)) ≤ ceiling k t L) :
    price B n g s+(a+(b+(c+invoice x n g s sel marker move select))) ≤
      ceiling (k+5+5+5+5) t L := by
  have h := price_le B x n g s sel marker move select
  have q := Memory.include_input two old
  have u := Spool.amplify (k+5+5) t L two
  have v := Spool.amplify (k+5+5+5) t L two
  omega

/-- A common degree for the actual selected counter, the old
clock allowance, generated row transfers and earlier ledger. -/
theorem uniform_ribbon :
    ∃ k : ℕ, ∀ {V : Type} [LinearOrder V] [Fintype V] {t : ℕ} {td : NiceTD V}
      {G : SimpleGraph V}, td.RootValid G t → ∀ (B : ℕ) (a : Input V)
      (Q D : Finset (Sym2 V)) (selector : Bus (td.introEdges.card+1)),
      let m := td.introEdges.card
      let n := Nat.log 2 m + 1 + B
      let p := (Handoff.named t B td a Q D).1.previous.result
      let x := (framedPrepare t B td a Q D).value
      let old := Pulse.preparation t B td a Q D
      let added := Memory.Frame.price t B td a Q D
      let s := p.program.value
      let clock := Extent.increment n p.guard s
      let z := session n (marks B) s.tape s.input s.force s.permit selector
      let upper := ceiling k t ((Allocation.namedInput B td a Q D).length+B+2)
      (∀ i, z.unrank i+(clock+(added+(old+invoice x n p.guard s selector
        (Pulse.cost m) (downFee m) (fun v => v.unrank i)))) ≤ upper) ∧
      (∀ M, z.rank M+(clock+(added+(old+invoice x n p.guard s selector
        (Pulse.cost m+4*m) (upFee m) (fun v => v.rank M)))) ≤ upper) := by
  obtain ⟨k,h⟩ := Extent.uniform_extent
  refine ⟨k+5+5+5+5,?_⟩
  intro V ord fin t td G valid B a Q D selector
  obtain ⟨lo,hi⟩ := h valid B a Q D selector
  intro m n p x old added s clock z upper
  have two : 2 ≤ (Allocation.namedInput B td a Q D).length+B+2 := by omega
  have space : bankSize n m ≤ (Allocation.namedInput B td a Q D).length+B+2 :=
    (bank_input B td a Q D).trans (by omega)
  have same : z = ⟨Serial.session n p.guard s selector,fun _ => price B n p.guard s,
      fun _ => price B n p.guard s⟩ := named_session valid B a Q D selector
  rw [same]
  exact ⟨fun i => extend (k:=k) (t:=t) (a:=clock) (b:=added) (c:=old)
      two B x n p.guard s selector (Pulse.cost m) (downFee m) (fun v => v.unrank i) space (lo i),
    fun M => extend (k:=k) (t:=t) (a:=clock) (b:=added) (c:=old)
      two B x n p.guard s selector (Pulse.cost m+4*m) (upFee m) (fun v => v.rank M) space (hi M)⟩

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.extend
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.uniform_ribbon
