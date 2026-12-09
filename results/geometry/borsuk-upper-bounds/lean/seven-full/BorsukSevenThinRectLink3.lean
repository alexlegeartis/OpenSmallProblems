import BorsukSevenThinRectSelect
import BorsukSevenThinBlocks3
namespace OSP.Borsuk.ThinCertificate
set_option maxRecDepth 4096
set_option maxHeartbeats 0
theorem rect_link_3 (h : Fin 4) (t : Fin 5) :
    ∃ tree : QPProof QPLeaf, tree.check (leafOK (rectAt 3 h t).gate) (rectAt 3 h t).box=true := by
  fin_cases h <;> fin_cases t
  · exact ⟨Block3.t0,Block3.ok0⟩
  · exact ⟨Block3.t1,Block3.ok1⟩
  · exact ⟨Block3.t2,Block3.ok2⟩
  · exact ⟨Block3.t3,Block3.ok3⟩
  · exact ⟨Block3.t4,Block3.ok4⟩
  · exact ⟨Block3.t5,Block3.ok5⟩
  · exact ⟨Block3.t6,Block3.ok6⟩
  · exact ⟨Block3.t7,Block3.ok7⟩
  · exact ⟨Block3.t8,Block3.ok8⟩
  · exact ⟨Block3.t9,Block3.ok9⟩
  · exact ⟨Block3.t10,Block3.ok10⟩
  · exact ⟨Block3.t11,Block3.ok11⟩
  · exact ⟨Block3.t12,Block3.ok12⟩
  · exact ⟨Block3.t13,Block3.ok13⟩
  · exact ⟨Block3.t14,Block3.ok14⟩
  · exact ⟨Block3.t15,Block3.ok15⟩
  · exact ⟨Block3.t16,Block3.ok16⟩
  · exact ⟨Block3.t17,Block3.ok17⟩
  · exact ⟨Block3.t18,Block3.ok18⟩
  · exact ⟨Block3.t19,Block3.ok19⟩
#print axioms rect_link_3
end OSP.Borsuk.ThinCertificate
