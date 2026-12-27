import MathProofs.DyadicRank.PageStore

/-! Fill the word store directly from the encoded template.
Page numbers and the cursor fit even for zero pages. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap
open Arena (narrow narrow_ok)
open Cache.Slots.Deferred (cursorWidth)

def boot (n m : ℕ) : Option (PageStore n m × ℕ) :=
  (provision n (universal n)).map fun z =>
    let d := cursorWidth m
    let r := fill (encodePage z.1) d (pageWidth n) m
    (⟨r.1,(numberPages m).cells,narrow d 0⟩,z.2 + r.2 + fillFee d d m + d)

theorem boot_spec (n m : ℕ) :
    ∃ r s, boot n m = some (r,startup n m) ∧ makePages n m = some (s,startup n m) ∧
      Inventory s (List.finRange m) ∧ Backed r s := by
  obtain ⟨a,he,ha,_⟩ := provision_spec (universal_ports n)
  obtain ⟨s,hs,hx⟩ := makePages_spec n m
  let r : PageStore n m :=
    ⟨Array.replicate m (encodePage a),(numberPages m).cells,narrow _ 0⟩
  have eq : (⟨Array.replicate m a,numberPages m⟩ : Pages n m) = s := by
    simp only [makePages,he,Option.map_some,fill_eq a (cursorWidth m) (pageBits n) m (Packed.vertex_fit m)] at hs
    exact congrArg Prod.fst (Option.some.inj hs)
  refine ⟨r,s,?_,hs,hx,⟨⟨_,hx⟩,by simp [r],?_,?_⟩⟩
  · have hf : fillFee (cursorWidth m) (pageWidth n) m =
        fillFee (cursorWidth m) (pageBits n) m := by rw [pageWidth_eq]
    simp only [boot,he,Option.map_some,fill_eq (encodePage a) (cursorWidth m) (pageWidth n) m (Packed.vertex_fit m),
      startup,r,hf]
  · rw [← eq]
    change FreeStack.mk (numberPages m).cells (narrow (cursorWidth m) 0).val =
      FreeStack.mk (numberPages m).cells 0
    rw [narrow_ok (cursorWidth m) 0 (by positivity)]
  · intro i
    rw [← eq]
    simp [r,PageStore.read,Pages.atPage,Array.getElem?_replicate,i.isLt,decodePage_encode ha]

end DyadicRank.Sieve.Pinned.Discovery.Bitmap
