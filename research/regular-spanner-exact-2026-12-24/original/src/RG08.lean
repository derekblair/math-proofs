import HubRangeJoin
import R613
import R615
import R617
import R619
import R621
import R623
import R625
import R627
import R629
import R631
import R633
import R635
import R637
import R639
import R641
import R643
import R645
import R647
import R649
import R651
namespace HubEndpointCheck
theorem rowsGroup08 : rows 613 652=true := (rows_join (l:=613) (m:=632) (h:=652) (by decide) (by decide) (rows_join (l:=613) (m:=622) (h:=632) (by decide) (by decide) (rows_join (l:=613) (m:=616) (h:=622) (by decide) (by decide) (rows_join (l:=613) (m:=614) (h:=616) (by decide) (by decide) checkedR613 checkedR615) (rows_join (l:=617) (m:=618) (h:=622) (by decide) (by decide) checkedR617 (rows_join (l:=619) (m:=620) (h:=622) (by decide) (by decide) checkedR619 checkedR621))) (rows_join (l:=623) (m:=626) (h:=632) (by decide) (by decide) (rows_join (l:=623) (m:=624) (h:=626) (by decide) (by decide) checkedR623 checkedR625) (rows_join (l:=627) (m:=628) (h:=632) (by decide) (by decide) checkedR627 (rows_join (l:=629) (m:=630) (h:=632) (by decide) (by decide) checkedR629 checkedR631)))) (rows_join (l:=633) (m:=642) (h:=652) (by decide) (by decide) (rows_join (l:=633) (m:=636) (h:=642) (by decide) (by decide) (rows_join (l:=633) (m:=634) (h:=636) (by decide) (by decide) checkedR633 checkedR635) (rows_join (l:=637) (m:=638) (h:=642) (by decide) (by decide) checkedR637 (rows_join (l:=639) (m:=640) (h:=642) (by decide) (by decide) checkedR639 checkedR641))) (rows_join (l:=643) (m:=646) (h:=652) (by decide) (by decide) (rows_join (l:=643) (m:=644) (h:=646) (by decide) (by decide) checkedR643 checkedR645) (rows_join (l:=647) (m:=648) (h:=652) (by decide) (by decide) checkedR647 (rows_join (l:=649) (m:=650) (h:=652) (by decide) (by decide) checkedR649 checkedR651)))))
#print axioms rowsGroup08
end HubEndpointCheck
