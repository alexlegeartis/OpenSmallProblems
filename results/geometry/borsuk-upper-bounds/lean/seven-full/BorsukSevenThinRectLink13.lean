import BorsukSevenThinRectSelect
import BorsukSevenThinBlocks13
namespace OSP.Borsuk.ThinCertificate
set_option maxRecDepth 4096
set_option maxHeartbeats 0
theorem rect_link_13 (h : Fin 4) (t : Fin 5) :
    ∃ tree : QPProof QPLeaf, tree.check (leafOK (rectAt 13 h t).gate) (rectAt 13 h t).box=true := by
  fin_cases h <;> fin_cases t
  · exact ⟨Block13.t0,Block13.ok0⟩
  · exact ⟨Block13.t1,Block13.ok1⟩
  · exact ⟨Block13.t2,Block13.ok2⟩
  · exact ⟨Block13.t3,Block13.ok3⟩
  · exact ⟨Block13.t4,Block13.ok4⟩
  · exact ⟨Block13.t5,Block13.ok5⟩
  · exact ⟨Block13.t6,Block13.ok6⟩
  · exact ⟨Block13.t7,Block13.ok7⟩
  · exact ⟨Block13.t8,Block13.ok8⟩
  · exact ⟨Block13.t9,Block13.ok9⟩
  · exact ⟨Block13.t10,Block13.ok10⟩
  · exact ⟨Block13.t11,Block13.ok11⟩
  · exact ⟨Block13.t12,Block13.ok12⟩
  · exact ⟨Block13.t13,Block13.ok13⟩
  · exact ⟨Block13.t14,Block13.ok14⟩
  · exact ⟨Block13.t15,Block13.ok15⟩
  · exact ⟨Block13.t16,Block13.ok16⟩
  · exact ⟨Block13.t17,Block13.ok17⟩
  · exact ⟨Block13.t18,Block13.ok18⟩
  · exact ⟨Block13.t19,Block13.ok19⟩
#print axioms rect_link_13
end OSP.Borsuk.ThinCertificate
