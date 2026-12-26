import Matrix90KeyDefs
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keyChunk036 : List (Fin 1291) := [360, 361, 362, 363, 364, 365, 366, 367, 368, 369]
theorem keyChunk036_pass : keyChunk036.all keyCheck=true := by decide
#print axioms keyChunk036_pass
end Stencil90
