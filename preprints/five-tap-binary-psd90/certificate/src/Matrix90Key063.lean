import Matrix90KeyDefs
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keyChunk063 : List (Fin 1291) := [630, 631, 632, 633, 634, 635, 636, 637, 638, 639]
theorem keyChunk063_pass : keyChunk063.all keyCheck=true := by decide
#print axioms keyChunk063_pass
end Stencil90
