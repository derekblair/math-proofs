import Matrix90KeyDefs
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keyChunk094 : List (Fin 1291) := [940, 941, 942, 943, 944, 945, 946, 947, 948, 949]
theorem keyChunk094_pass : keyChunk094.all keyCheck=true := by decide
#print axioms keyChunk094_pass
end Stencil90
