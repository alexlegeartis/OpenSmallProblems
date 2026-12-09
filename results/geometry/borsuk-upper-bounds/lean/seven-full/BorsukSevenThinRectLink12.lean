import BorsukSevenThinRectSelect
import BorsukSevenThinBlocks12
namespace OSP.Borsuk.ThinCertificate
set_option maxRecDepth 4096
set_option maxHeartbeats 0
theorem rect_link_12 (h : Fin 4) (t : Fin 5) :
    ∃ tree : QPProof QPLeaf, tree.check (leafOK (rectAt 12 h t).gate) (rectAt 12 h t).box=true := by
  fin_cases h <;> fin_cases t
  · exact ⟨Block12.t0,Block12.ok0⟩
  · exact ⟨Block12.t1,Block12.ok1⟩
  · exact ⟨Block12.t2,Block12.ok2⟩
  · exact ⟨Block12.t3,Block12.ok3⟩
  · exact ⟨Block12.t4,Block12.ok4⟩
  · exact ⟨Block12.t5,Block12.ok5⟩
  · exact ⟨Block12.t6,Block12.ok6⟩
  · exact ⟨Block12.t7,Block12.ok7⟩
  · exact ⟨Block12.t8,Block12.ok8⟩
  · exact ⟨Block12.t9,Block12.ok9⟩
  · exact ⟨Block12.t10,Block12.ok10⟩
  · exact ⟨Block12.t11,Block12.ok11⟩
  · exact ⟨Block12.t12,Block12.ok12⟩
  · exact ⟨Block12.t13,Block12.ok13⟩
  · exact ⟨Block12.t14,Block12.ok14⟩
  · exact ⟨Block12.t15,Block12.ok15⟩
  · exact ⟨Block12.t16,Block12.ok16⟩
  · exact ⟨Block12.t17,Block12.ok17⟩
  · exact ⟨Block12.t18,Block12.ok18⟩
  · exact ⟨Block12.t19,Block12.ok19⟩
#print axioms rect_link_12
end OSP.Borsuk.ThinCertificate
