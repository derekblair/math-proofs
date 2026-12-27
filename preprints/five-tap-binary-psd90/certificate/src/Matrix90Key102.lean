import Matrix90KeyDefs
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keyChunk102 : List (Fin 1291) := [1020, 1021, 1022, 1023, 1024, 1025, 1026, 1027, 1028, 1029]
theorem keyChunk102_pass : keyChunk102.all keyCheck=true := by decide
#print axioms keyChunk102_pass
end Stencil90
