import Matrix90Row00
import Matrix90Row01
import Matrix90Row02
import Matrix90Row03
import Matrix90Row04
import Matrix90Row05
import Matrix90Row06
import Matrix90Row07
import Matrix90Row08
import Matrix90Row09
import Matrix90Row10
import Matrix90Row11
import Matrix90Row12
import Matrix90Row13
import Matrix90Row14
import Matrix90Row15
import Matrix90Row16
import Matrix90Row17
import Matrix90Row18
import Matrix90Row19
import Matrix90Row20
import Matrix90Row21
import Matrix90Row22
import Matrix90Row23
import Matrix90Row24
import Matrix90Row25
import Matrix90Row26
import Matrix90Row27
import Matrix90Row28
import Matrix90Row29
import Matrix90Row30
import Matrix90Row31
import Matrix90Row32
import Matrix90Row33
import Matrix90Row34
import Matrix90Row35
import Matrix90Row36
import Matrix90Row37
import Matrix90Row38
import Matrix90Row39
import Matrix90Row40
import Matrix90Row41
import Matrix90Row42
import Matrix90Row43
import Matrix90Row44
import Matrix90Row45
import Matrix90Row46
import Matrix90Row47
import Matrix90Row48
import Matrix90Row49
import Matrix90Row50
import Matrix90Row51
import Matrix90Row52
import Matrix90Row53
import Matrix90Row54
import Matrix90Row55
import Matrix90Row56
import Matrix90Row57
import Matrix90Row58
import Matrix90Row59
import Matrix90Row60
import Matrix90Row61
import Matrix90Row62
import Matrix90Row63
import Matrix90Row64
import Matrix90Row65
import Matrix90Row66
import Matrix90Row67
import Matrix90Row68
import Matrix90Row69
import Matrix90Row70
import Matrix90Row71
import Matrix90Row72
import Matrix90Row73
import Matrix90Row74
import Matrix90Row75
import Matrix90Row76
import Matrix90Row77
import Matrix90Row78
import Matrix90Row79
import Matrix90Row80
import Matrix90Row81
import Matrix90Row82
import Matrix90Row83
import Matrix90Row84
import Matrix90Row85
import Matrix90Row86
import Matrix90Row87
import Matrix90Row88
import Matrix90Row89
open scoped BigOperators
open Finset StencilPSD
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem res_all (i j : Fin 90) : |scale*q i j-(∑ b : Fin 90,U i b*U j b)-(if i=j then delta else 0)|≤c := by
  fin_cases i
  · exact rowResidual00 j
  · exact rowResidual01 j
  · exact rowResidual02 j
  · exact rowResidual03 j
  · exact rowResidual04 j
  · exact rowResidual05 j
  · exact rowResidual06 j
  · exact rowResidual07 j
  · exact rowResidual08 j
  · exact rowResidual09 j
  · exact rowResidual10 j
  · exact rowResidual11 j
  · exact rowResidual12 j
  · exact rowResidual13 j
  · exact rowResidual14 j
  · exact rowResidual15 j
  · exact rowResidual16 j
  · exact rowResidual17 j
  · exact rowResidual18 j
  · exact rowResidual19 j
  · exact rowResidual20 j
  · exact rowResidual21 j
  · exact rowResidual22 j
  · exact rowResidual23 j
  · exact rowResidual24 j
  · exact rowResidual25 j
  · exact rowResidual26 j
  · exact rowResidual27 j
  · exact rowResidual28 j
  · exact rowResidual29 j
  · exact rowResidual30 j
  · exact rowResidual31 j
  · exact rowResidual32 j
  · exact rowResidual33 j
  · exact rowResidual34 j
  · exact rowResidual35 j
  · exact rowResidual36 j
  · exact rowResidual37 j
  · exact rowResidual38 j
  · exact rowResidual39 j
  · exact rowResidual40 j
  · exact rowResidual41 j
  · exact rowResidual42 j
  · exact rowResidual43 j
  · exact rowResidual44 j
  · exact rowResidual45 j
  · exact rowResidual46 j
  · exact rowResidual47 j
  · exact rowResidual48 j
  · exact rowResidual49 j
  · exact rowResidual50 j
  · exact rowResidual51 j
  · exact rowResidual52 j
  · exact rowResidual53 j
  · exact rowResidual54 j
  · exact rowResidual55 j
  · exact rowResidual56 j
  · exact rowResidual57 j
  · exact rowResidual58 j
  · exact rowResidual59 j
  · exact rowResidual60 j
  · exact rowResidual61 j
  · exact rowResidual62 j
  · exact rowResidual63 j
  · exact rowResidual64 j
  · exact rowResidual65 j
  · exact rowResidual66 j
  · exact rowResidual67 j
  · exact rowResidual68 j
  · exact rowResidual69 j
  · exact rowResidual70 j
  · exact rowResidual71 j
  · exact rowResidual72 j
  · exact rowResidual73 j
  · exact rowResidual74 j
  · exact rowResidual75 j
  · exact rowResidual76 j
  · exact rowResidual77 j
  · exact rowResidual78 j
  · exact rowResidual79 j
  · exact rowResidual80 j
  · exact rowResidual81 j
  · exact rowResidual82 j
  · exact rowResidual83 j
  · exact rowResidual84 j
  · exact rowResidual85 j
  · exact rowResidual86 j
  · exact rowResidual87 j
  · exact rowResidual88 j
  · exact rowResidual89 j
#print axioms res_all
theorem sym_all (i j : Fin 90) : q i j=q j i := by
  fin_cases i
  · exact rowSym00 j
  · exact rowSym01 j
  · exact rowSym02 j
  · exact rowSym03 j
  · exact rowSym04 j
  · exact rowSym05 j
  · exact rowSym06 j
  · exact rowSym07 j
  · exact rowSym08 j
  · exact rowSym09 j
  · exact rowSym10 j
  · exact rowSym11 j
  · exact rowSym12 j
  · exact rowSym13 j
  · exact rowSym14 j
  · exact rowSym15 j
  · exact rowSym16 j
  · exact rowSym17 j
  · exact rowSym18 j
  · exact rowSym19 j
  · exact rowSym20 j
  · exact rowSym21 j
  · exact rowSym22 j
  · exact rowSym23 j
  · exact rowSym24 j
  · exact rowSym25 j
  · exact rowSym26 j
  · exact rowSym27 j
  · exact rowSym28 j
  · exact rowSym29 j
  · exact rowSym30 j
  · exact rowSym31 j
  · exact rowSym32 j
  · exact rowSym33 j
  · exact rowSym34 j
  · exact rowSym35 j
  · exact rowSym36 j
  · exact rowSym37 j
  · exact rowSym38 j
  · exact rowSym39 j
  · exact rowSym40 j
  · exact rowSym41 j
  · exact rowSym42 j
  · exact rowSym43 j
  · exact rowSym44 j
  · exact rowSym45 j
  · exact rowSym46 j
  · exact rowSym47 j
  · exact rowSym48 j
  · exact rowSym49 j
  · exact rowSym50 j
  · exact rowSym51 j
  · exact rowSym52 j
  · exact rowSym53 j
  · exact rowSym54 j
  · exact rowSym55 j
  · exact rowSym56 j
  · exact rowSym57 j
  · exact rowSym58 j
  · exact rowSym59 j
  · exact rowSym60 j
  · exact rowSym61 j
  · exact rowSym62 j
  · exact rowSym63 j
  · exact rowSym64 j
  · exact rowSym65 j
  · exact rowSym66 j
  · exact rowSym67 j
  · exact rowSym68 j
  · exact rowSym69 j
  · exact rowSym70 j
  · exact rowSym71 j
  · exact rowSym72 j
  · exact rowSym73 j
  · exact rowSym74 j
  · exact rowSym75 j
  · exact rowSym76 j
  · exact rowSym77 j
  · exact rowSym78 j
  · exact rowSym79 j
  · exact rowSym80 j
  · exact rowSym81 j
  · exact rowSym82 j
  · exact rowSym83 j
  · exact rowSym84 j
  · exact rowSym85 j
  · exact rowSym86 j
  · exact rowSym87 j
  · exact rowSym88 j
  · exact rowSym89 j
#print axioms sym_all
theorem diff_all (i j : Fin 90) (v : Fin 5) : diff (g (i,j)) v=W i v-W j v := by
  fin_cases i
  · exact rowDiff00 j v
  · exact rowDiff01 j v
  · exact rowDiff02 j v
  · exact rowDiff03 j v
  · exact rowDiff04 j v
  · exact rowDiff05 j v
  · exact rowDiff06 j v
  · exact rowDiff07 j v
  · exact rowDiff08 j v
  · exact rowDiff09 j v
  · exact rowDiff10 j v
  · exact rowDiff11 j v
  · exact rowDiff12 j v
  · exact rowDiff13 j v
  · exact rowDiff14 j v
  · exact rowDiff15 j v
  · exact rowDiff16 j v
  · exact rowDiff17 j v
  · exact rowDiff18 j v
  · exact rowDiff19 j v
  · exact rowDiff20 j v
  · exact rowDiff21 j v
  · exact rowDiff22 j v
  · exact rowDiff23 j v
  · exact rowDiff24 j v
  · exact rowDiff25 j v
  · exact rowDiff26 j v
  · exact rowDiff27 j v
  · exact rowDiff28 j v
  · exact rowDiff29 j v
  · exact rowDiff30 j v
  · exact rowDiff31 j v
  · exact rowDiff32 j v
  · exact rowDiff33 j v
  · exact rowDiff34 j v
  · exact rowDiff35 j v
  · exact rowDiff36 j v
  · exact rowDiff37 j v
  · exact rowDiff38 j v
  · exact rowDiff39 j v
  · exact rowDiff40 j v
  · exact rowDiff41 j v
  · exact rowDiff42 j v
  · exact rowDiff43 j v
  · exact rowDiff44 j v
  · exact rowDiff45 j v
  · exact rowDiff46 j v
  · exact rowDiff47 j v
  · exact rowDiff48 j v
  · exact rowDiff49 j v
  · exact rowDiff50 j v
  · exact rowDiff51 j v
  · exact rowDiff52 j v
  · exact rowDiff53 j v
  · exact rowDiff54 j v
  · exact rowDiff55 j v
  · exact rowDiff56 j v
  · exact rowDiff57 j v
  · exact rowDiff58 j v
  · exact rowDiff59 j v
  · exact rowDiff60 j v
  · exact rowDiff61 j v
  · exact rowDiff62 j v
  · exact rowDiff63 j v
  · exact rowDiff64 j v
  · exact rowDiff65 j v
  · exact rowDiff66 j v
  · exact rowDiff67 j v
  · exact rowDiff68 j v
  · exact rowDiff69 j v
  · exact rowDiff70 j v
  · exact rowDiff71 j v
  · exact rowDiff72 j v
  · exact rowDiff73 j v
  · exact rowDiff74 j v
  · exact rowDiff75 j v
  · exact rowDiff76 j v
  · exact rowDiff77 j v
  · exact rowDiff78 j v
  · exact rowDiff79 j v
  · exact rowDiff80 j v
  · exact rowDiff81 j v
  · exact rowDiff82 j v
  · exact rowDiff83 j v
  · exact rowDiff84 j v
  · exact rowDiff85 j v
  · exact rowDiff86 j v
  · exact rowDiff87 j v
  · exact rowDiff88 j v
  · exact rowDiff89 j v
#print axioms diff_all
theorem cover_all (i j : Fin 90) : (i,j)∈members (g (i,j)) := by
  fin_cases i
  · exact rowCoverage00 j
  · exact rowCoverage01 j
  · exact rowCoverage02 j
  · exact rowCoverage03 j
  · exact rowCoverage04 j
  · exact rowCoverage05 j
  · exact rowCoverage06 j
  · exact rowCoverage07 j
  · exact rowCoverage08 j
  · exact rowCoverage09 j
  · exact rowCoverage10 j
  · exact rowCoverage11 j
  · exact rowCoverage12 j
  · exact rowCoverage13 j
  · exact rowCoverage14 j
  · exact rowCoverage15 j
  · exact rowCoverage16 j
  · exact rowCoverage17 j
  · exact rowCoverage18 j
  · exact rowCoverage19 j
  · exact rowCoverage20 j
  · exact rowCoverage21 j
  · exact rowCoverage22 j
  · exact rowCoverage23 j
  · exact rowCoverage24 j
  · exact rowCoverage25 j
  · exact rowCoverage26 j
  · exact rowCoverage27 j
  · exact rowCoverage28 j
  · exact rowCoverage29 j
  · exact rowCoverage30 j
  · exact rowCoverage31 j
  · exact rowCoverage32 j
  · exact rowCoverage33 j
  · exact rowCoverage34 j
  · exact rowCoverage35 j
  · exact rowCoverage36 j
  · exact rowCoverage37 j
  · exact rowCoverage38 j
  · exact rowCoverage39 j
  · exact rowCoverage40 j
  · exact rowCoverage41 j
  · exact rowCoverage42 j
  · exact rowCoverage43 j
  · exact rowCoverage44 j
  · exact rowCoverage45 j
  · exact rowCoverage46 j
  · exact rowCoverage47 j
  · exact rowCoverage48 j
  · exact rowCoverage49 j
  · exact rowCoverage50 j
  · exact rowCoverage51 j
  · exact rowCoverage52 j
  · exact rowCoverage53 j
  · exact rowCoverage54 j
  · exact rowCoverage55 j
  · exact rowCoverage56 j
  · exact rowCoverage57 j
  · exact rowCoverage58 j
  · exact rowCoverage59 j
  · exact rowCoverage60 j
  · exact rowCoverage61 j
  · exact rowCoverage62 j
  · exact rowCoverage63 j
  · exact rowCoverage64 j
  · exact rowCoverage65 j
  · exact rowCoverage66 j
  · exact rowCoverage67 j
  · exact rowCoverage68 j
  · exact rowCoverage69 j
  · exact rowCoverage70 j
  · exact rowCoverage71 j
  · exact rowCoverage72 j
  · exact rowCoverage73 j
  · exact rowCoverage74 j
  · exact rowCoverage75 j
  · exact rowCoverage76 j
  · exact rowCoverage77 j
  · exact rowCoverage78 j
  · exact rowCoverage79 j
  · exact rowCoverage80 j
  · exact rowCoverage81 j
  · exact rowCoverage82 j
  · exact rowCoverage83 j
  · exact rowCoverage84 j
  · exact rowCoverage85 j
  · exact rowCoverage86 j
  · exact rowCoverage87 j
  · exact rowCoverage88 j
  · exact rowCoverage89 j
#print axioms cover_all
theorem Q_psd : Q.PosSemidef := by
  exact integer_rounded_gram_psd q U scale delta c (by decide) (by decide) (by decide) sym_all res_all
#print axioms Q_psd
end Stencil90
