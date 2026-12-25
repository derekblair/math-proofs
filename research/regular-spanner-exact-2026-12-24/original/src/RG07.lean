import HubRangeJoin
import R573
import R575
import R577
import R579
import R581
import R583
import R585
import R587
import R589
import R591
import R593
import R595
import R597
import R599
import R601
import R603
import R605
import R607
import R609
import R611
namespace HubEndpointCheck
theorem rowsGroup07 : rows 573 612=true := (rows_join (l:=573) (m:=592) (h:=612) (by decide) (by decide) (rows_join (l:=573) (m:=582) (h:=592) (by decide) (by decide) (rows_join (l:=573) (m:=576) (h:=582) (by decide) (by decide) (rows_join (l:=573) (m:=574) (h:=576) (by decide) (by decide) checkedR573 checkedR575) (rows_join (l:=577) (m:=578) (h:=582) (by decide) (by decide) checkedR577 (rows_join (l:=579) (m:=580) (h:=582) (by decide) (by decide) checkedR579 checkedR581))) (rows_join (l:=583) (m:=586) (h:=592) (by decide) (by decide) (rows_join (l:=583) (m:=584) (h:=586) (by decide) (by decide) checkedR583 checkedR585) (rows_join (l:=587) (m:=588) (h:=592) (by decide) (by decide) checkedR587 (rows_join (l:=589) (m:=590) (h:=592) (by decide) (by decide) checkedR589 checkedR591)))) (rows_join (l:=593) (m:=602) (h:=612) (by decide) (by decide) (rows_join (l:=593) (m:=596) (h:=602) (by decide) (by decide) (rows_join (l:=593) (m:=594) (h:=596) (by decide) (by decide) checkedR593 checkedR595) (rows_join (l:=597) (m:=598) (h:=602) (by decide) (by decide) checkedR597 (rows_join (l:=599) (m:=600) (h:=602) (by decide) (by decide) checkedR599 checkedR601))) (rows_join (l:=603) (m:=606) (h:=612) (by decide) (by decide) (rows_join (l:=603) (m:=604) (h:=606) (by decide) (by decide) checkedR603 checkedR605) (rows_join (l:=607) (m:=608) (h:=612) (by decide) (by decide) checkedR607 (rows_join (l:=609) (m:=610) (h:=612) (by decide) (by decide) checkedR609 checkedR611)))))
#print axioms rowsGroup07
end HubEndpointCheck
