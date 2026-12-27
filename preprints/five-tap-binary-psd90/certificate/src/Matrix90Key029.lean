import Matrix90KeyDefs
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keyChunk029 : List (Fin 1291) := [290, 291, 292, 293, 294, 295, 296, 297, 298, 299]
theorem keyChunk029_pass : keyChunk029.all keyCheck=true := by decide
#print axioms keyChunk029_pass
end Stencil90
