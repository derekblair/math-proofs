import MathProofs.HasseJump.AnnotationReaderTime
import MathProofs.HasseJump.CountDistinct
import MathProofs.HasseJump.CertificateCost

/-! # List representations of variable-palette reports

Lists stand for sets only when decoded. Neither the input nor a transition
has to put its entries in a canonical order.
-/

namespace HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire
open HasseTreedepth Param

abbrev BaseData (K : Type) :=
  List K × List (K × K) × List (K × K) × List (K × K)

abbrev More (G : Type → Type) (K : Type) :=
  BaseData K × List (G (K × Bool))

abbrev StoreData := More (More (More (More BaseData)))

variable {K I : Type}

def marked (e : K → I) (z : K × Bool) := (e z.1,z.2)

variable [DecidableEq I]

def baseRead (e : K → I) (s : BaseData K) : Raw I :=
  ⟨(s.1.map e).toFinset,(s.2.1.map (Raw.relabel e)).toFinset,
    (s.2.2.1.map (Raw.relabel e)).toFinset,(s.2.2.2.map (Raw.relabel e)).toFinset⟩

def moreRead {G F : Type → Type} [DecidableEq (F (I × Bool))]
    (e : K → I) (d : G (K × Bool) → F (I × Bool)) (s : More G K) : Next F I :=
  (baseRead e s.1,(s.2.map d).toFinset)

def readOne (e : K → I) : More BaseData K → Next Raw I :=
  moreRead (G := BaseData) (F := Raw) e (baseRead (marked e))

def readTwo (e : K → I) : More (More BaseData) K → Next (Next Raw) I :=
  moreRead (G := More BaseData) (F := Next Raw) e (readOne (marked e))

def readThree (e : K → I) : More (More (More BaseData)) K → Next (Next (Next Raw)) I :=
  letI := ground.lift.lift.eq (I × Bool)
  moreRead (G := More (More BaseData)) (F := Next (Next Raw)) e (readTwo (marked e))

def storeRead (e : K → I) : StoreData K → Store I :=
  letI := ground.lift.lift.lift.eq (I × Bool)
  moreRead (G := More (More (More BaseData))) (F := Next (Next (Next Raw)))
    e (readThree (marked e))

abbrev Entry (K : Type) := StoreData (Ports K) × Bool

def portMap (e : K → I) (z : Ports K) : Ports I := (e z.1,z.2)

def entryRead (e : K → I) (s : Entry K) : Report I :=
  (storeRead (portMap e) s.1,s.2)

end HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire
