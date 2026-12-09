import BorsukSevenThinRectSelect
import BorsukSevenThinBlocks9
namespace OSP.Borsuk.ThinCertificate
set_option maxRecDepth 4096
set_option maxHeartbeats 0
theorem rect_link_9 (h : Fin 4) (t : Fin 5) :
    ∃ tree : QPProof QPLeaf, tree.check (leafOK (rectAt 9 h t).gate) (rectAt 9 h t).box=true := by
  fin_cases h <;> fin_cases t
  · exact ⟨Block9.t0,Block9.ok0⟩
  · exact ⟨Block9.t1,Block9.ok1⟩
  · exact ⟨Block9.t2,Block9.ok2⟩
  · exact ⟨Block9.t3,Block9.ok3⟩
  · exact ⟨Block9.t4,Block9.ok4⟩
  · exact ⟨Block9.t5,Block9.ok5⟩
  · exact ⟨Block9.t6,Block9.ok6⟩
  · exact ⟨Block9.t7,Block9.ok7⟩
  · exact ⟨Block9.t8,Block9.ok8⟩
  · exact ⟨Block9.t9,Block9.ok9⟩
  · exact ⟨Block9.t10,Block9.ok10⟩
  · exact ⟨Block9.t11,Block9.ok11⟩
  · exact ⟨Block9.t12,Block9.ok12⟩
  · exact ⟨Block9.t13,Block9.ok13⟩
  · exact ⟨Block9.t14,Block9.ok14⟩
  · exact ⟨Block9.t15,Block9.ok15⟩
  · exact ⟨Block9.t16,Block9.ok16⟩
  · exact ⟨Block9.t17,Block9.ok17⟩
  · exact ⟨Block9.t18,Block9.ok18⟩
  · exact ⟨Block9.t19,Block9.ok19⟩
#print axioms rect_link_9
end OSP.Borsuk.ThinCertificate
