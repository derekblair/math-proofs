import Matrix90KeyDefs
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keyChunk090 : List (Fin 1291) := [900, 901, 902, 903, 904, 905, 906, 907, 908, 909]
theorem keyChunk090_pass : keyChunk090.all keyCheck=true := by decide
#print axioms keyChunk090_pass
end Stencil90
