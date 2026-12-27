import Matrix90KeyDefs
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keyChunk007 : List (Fin 1291) := [70, 71, 72, 73, 74, 75, 76, 77, 78, 79]
theorem keyChunk007_pass : keyChunk007.all keyCheck=true := by decide
#print axioms keyChunk007_pass
end Stencil90
