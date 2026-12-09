import BorsukSevenThinRectSelect
import BorsukSevenThinBlocks11
namespace OSP.Borsuk.ThinCertificate
set_option maxRecDepth 4096
set_option maxHeartbeats 0
theorem rect_link_11 (h : Fin 4) (t : Fin 5) :
    ∃ tree : QPProof QPLeaf, tree.check (leafOK (rectAt 11 h t).gate) (rectAt 11 h t).box=true := by
  fin_cases h <;> fin_cases t
  · exact ⟨Block11.t0,Block11.ok0⟩
  · exact ⟨Block11.t1,Block11.ok1⟩
  · exact ⟨Block11.t2,Block11.ok2⟩
  · exact ⟨Block11.t3,Block11.ok3⟩
  · exact ⟨Block11.t4,Block11.ok4⟩
  · exact ⟨Block11.t5,Block11.ok5⟩
  · exact ⟨Block11.t6,Block11.ok6⟩
  · exact ⟨Block11.t7,Block11.ok7⟩
  · exact ⟨Block11.t8,Block11.ok8⟩
  · exact ⟨Block11.t9,Block11.ok9⟩
  · exact ⟨Block11.t10,Block11.ok10⟩
  · exact ⟨Block11.t11,Block11.ok11⟩
  · exact ⟨Block11.t12,Block11.ok12⟩
  · exact ⟨Block11.t13,Block11.ok13⟩
  · exact ⟨Block11.t14,Block11.ok14⟩
  · exact ⟨Block11.t15,Block11.ok15⟩
  · exact ⟨Block11.t16,Block11.ok16⟩
  · exact ⟨Block11.t17,Block11.ok17⟩
  · exact ⟨Block11.t18,Block11.ok18⟩
  · exact ⟨Block11.t19,Block11.ok19⟩
#print axioms rect_link_11
end OSP.Borsuk.ThinCertificate
