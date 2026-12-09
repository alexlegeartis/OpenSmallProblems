import BorsukSevenThinRectSelect
import BorsukSevenThinBlocks7
namespace OSP.Borsuk.ThinCertificate
set_option maxRecDepth 4096
set_option maxHeartbeats 0
theorem rect_link_7 (h : Fin 4) (t : Fin 5) :
    ∃ tree : QPProof QPLeaf, tree.check (leafOK (rectAt 7 h t).gate) (rectAt 7 h t).box=true := by
  fin_cases h <;> fin_cases t
  · exact ⟨Block7.t0,Block7.ok0⟩
  · exact ⟨Block7.t1,Block7.ok1⟩
  · exact ⟨Block7.t2,Block7.ok2⟩
  · exact ⟨Block7.t3,Block7.ok3⟩
  · exact ⟨Block7.t4,Block7.ok4⟩
  · exact ⟨Block7.t5,Block7.ok5⟩
  · exact ⟨Block7.t6,Block7.ok6⟩
  · exact ⟨Block7.t7,Block7.ok7⟩
  · exact ⟨Block7.t8,Block7.ok8⟩
  · exact ⟨Block7.t9,Block7.ok9⟩
  · exact ⟨Block7.t10,Block7.ok10⟩
  · exact ⟨Block7.t11,Block7.ok11⟩
  · exact ⟨Block7.t12,Block7.ok12⟩
  · exact ⟨Block7.t13,Block7.ok13⟩
  · exact ⟨Block7.t14,Block7.ok14⟩
  · exact ⟨Block7.t15,Block7.ok15⟩
  · exact ⟨Block7.t16,Block7.ok16⟩
  · exact ⟨Block7.t17,Block7.ok17⟩
  · exact ⟨Block7.t18,Block7.ok18⟩
  · exact ⟨Block7.t19,Block7.ok19⟩
#print axioms rect_link_7
end OSP.Borsuk.ThinCertificate
