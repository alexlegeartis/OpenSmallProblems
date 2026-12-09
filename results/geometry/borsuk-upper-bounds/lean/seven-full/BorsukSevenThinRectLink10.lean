import BorsukSevenThinRectSelect
import BorsukSevenThinBlocks10
namespace OSP.Borsuk.ThinCertificate
set_option maxRecDepth 4096
set_option maxHeartbeats 0
theorem rect_link_10 (h : Fin 4) (t : Fin 5) :
    ∃ tree : QPProof QPLeaf, tree.check (leafOK (rectAt 10 h t).gate) (rectAt 10 h t).box=true := by
  fin_cases h <;> fin_cases t
  · exact ⟨Block10.t0,Block10.ok0⟩
  · exact ⟨Block10.t1,Block10.ok1⟩
  · exact ⟨Block10.t2,Block10.ok2⟩
  · exact ⟨Block10.t3,Block10.ok3⟩
  · exact ⟨Block10.t4,Block10.ok4⟩
  · exact ⟨Block10.t5,Block10.ok5⟩
  · exact ⟨Block10.t6,Block10.ok6⟩
  · exact ⟨Block10.t7,Block10.ok7⟩
  · exact ⟨Block10.t8,Block10.ok8⟩
  · exact ⟨Block10.t9,Block10.ok9⟩
  · exact ⟨Block10.t10,Block10.ok10⟩
  · exact ⟨Block10.t11,Block10.ok11⟩
  · exact ⟨Block10.t12,Block10.ok12⟩
  · exact ⟨Block10.t13,Block10.ok13⟩
  · exact ⟨Block10.t14,Block10.ok14⟩
  · exact ⟨Block10.t15,Block10.ok15⟩
  · exact ⟨Block10.t16,Block10.ok16⟩
  · exact ⟨Block10.t17,Block10.ok17⟩
  · exact ⟨Block10.t18,Block10.ok18⟩
  · exact ⟨Block10.t19,Block10.ok19⟩
#print axioms rect_link_10
end OSP.Borsuk.ThinCertificate
