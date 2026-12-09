import BorsukSevenThinRectSelect
import BorsukSevenThinBlocks6
namespace OSP.Borsuk.ThinCertificate
set_option maxRecDepth 4096
set_option maxHeartbeats 0
theorem rect_link_6 (h : Fin 4) (t : Fin 5) :
    ∃ tree : QPProof QPLeaf, tree.check (leafOK (rectAt 6 h t).gate) (rectAt 6 h t).box=true := by
  fin_cases h <;> fin_cases t
  · exact ⟨Block6.t0,Block6.ok0⟩
  · exact ⟨Block6.t1,Block6.ok1⟩
  · exact ⟨Block6.t2,Block6.ok2⟩
  · exact ⟨Block6.t3,Block6.ok3⟩
  · exact ⟨Block6.t4,Block6.ok4⟩
  · exact ⟨Block6.t5,Block6.ok5⟩
  · exact ⟨Block6.t6,Block6.ok6⟩
  · exact ⟨Block6.t7,Block6.ok7⟩
  · exact ⟨Block6.t8,Block6.ok8⟩
  · exact ⟨Block6.t9,Block6.ok9⟩
  · exact ⟨Block6.t10,Block6.ok10⟩
  · exact ⟨Block6.t11,Block6.ok11⟩
  · exact ⟨Block6.t12,Block6.ok12⟩
  · exact ⟨Block6.t13,Block6.ok13⟩
  · exact ⟨Block6.t14,Block6.ok14⟩
  · exact ⟨Block6.t15,Block6.ok15⟩
  · exact ⟨Block6.t16,Block6.ok16⟩
  · exact ⟨Block6.t17,Block6.ok17⟩
  · exact ⟨Block6.t18,Block6.ok18⟩
  · exact ⟨Block6.t19,Block6.ok19⟩
#print axioms rect_link_6
end OSP.Borsuk.ThinCertificate
