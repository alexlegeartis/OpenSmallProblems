import BorsukSevenThinRectSelect
import BorsukSevenThinBlocks1
namespace OSP.Borsuk.ThinCertificate
set_option maxRecDepth 4096
set_option maxHeartbeats 0
theorem rect_link_1 (h : Fin 4) (t : Fin 5) :
    ∃ tree : QPProof QPLeaf, tree.check (leafOK (rectAt 1 h t).gate) (rectAt 1 h t).box=true := by
  fin_cases h <;> fin_cases t
  · exact ⟨Block1.t0,Block1.ok0⟩
  · exact ⟨Block1.t1,Block1.ok1⟩
  · exact ⟨Block1.t2,Block1.ok2⟩
  · exact ⟨Block1.t3,Block1.ok3⟩
  · exact ⟨Block1.t4,Block1.ok4⟩
  · exact ⟨Block1.t5,Block1.ok5⟩
  · exact ⟨Block1.t6,Block1.ok6⟩
  · exact ⟨Block1.t7,Block1.ok7⟩
  · exact ⟨Block1.t8,Block1.ok8⟩
  · exact ⟨Block1.t9,Block1.ok9⟩
  · exact ⟨Block1.t10,Block1.ok10⟩
  · exact ⟨Block1.t11,Block1.ok11⟩
  · exact ⟨Block1.t12,Block1.ok12⟩
  · exact ⟨Block1.t13,Block1.ok13⟩
  · exact ⟨Block1.t14,Block1.ok14⟩
  · exact ⟨Block1.t15,Block1.ok15⟩
  · exact ⟨Block1.t16,Block1.ok16⟩
  · exact ⟨Block1.t17,Block1.ok17⟩
  · exact ⟨Block1.t18,Block1.ok18⟩
  · exact ⟨Block1.t19,Block1.ok19⟩
#print axioms rect_link_1
end OSP.Borsuk.ThinCertificate
