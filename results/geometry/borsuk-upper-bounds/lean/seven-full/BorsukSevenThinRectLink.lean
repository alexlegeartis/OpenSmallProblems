import BorsukSevenThinRectLink0
import BorsukSevenThinRectLink1
import BorsukSevenThinRectLink2
import BorsukSevenThinRectLink3
import BorsukSevenThinRectLink4
import BorsukSevenThinRectLink5
import BorsukSevenThinRectLink6
import BorsukSevenThinRectLink7
import BorsukSevenThinRectLink8
import BorsukSevenThinRectLink9
import BorsukSevenThinRectLink10
import BorsukSevenThinRectLink11
import BorsukSevenThinRectLink12
import BorsukSevenThinRectLink13
namespace OSP.Borsuk.ThinCertificate
set_option maxRecDepth 4096
set_option maxHeartbeats 0
theorem rect_link (b : Fin 14) (h : Fin 4) (t : Fin 5) :
    ∃ tree : QPProof QPLeaf, tree.check (leafOK (rectAt b h t).gate) (rectAt b h t).box=true := by
  fin_cases b
  · exact rect_link_0 h t
  · exact rect_link_1 h t
  · exact rect_link_2 h t
  · exact rect_link_3 h t
  · exact rect_link_4 h t
  · exact rect_link_5 h t
  · exact rect_link_6 h t
  · exact rect_link_7 h t
  · exact rect_link_8 h t
  · exact rect_link_9 h t
  · exact rect_link_10 h t
  · exact rect_link_11 h t
  · exact rect_link_12 h t
  · exact rect_link_13 h t
#print axioms rect_link
end OSP.Borsuk.ThinCertificate
