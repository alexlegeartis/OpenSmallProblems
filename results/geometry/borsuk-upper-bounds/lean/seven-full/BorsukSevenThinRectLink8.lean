import BorsukSevenThinRectSelect
import BorsukSevenThinBlocks8
namespace OSP.Borsuk.ThinCertificate
set_option maxRecDepth 4096
set_option maxHeartbeats 0
theorem rect_link_8 (h : Fin 4) (t : Fin 5) :
    ∃ tree : QPProof QPLeaf, tree.check (leafOK (rectAt 8 h t).gate) (rectAt 8 h t).box=true := by
  fin_cases h <;> fin_cases t
  · exact ⟨Block8.t0,Block8.ok0⟩
  · exact ⟨Block8.t1,Block8.ok1⟩
  · exact ⟨Block8.t2,Block8.ok2⟩
  · exact ⟨Block8.t3,Block8.ok3⟩
  · exact ⟨Block8.t4,Block8.ok4⟩
  · exact ⟨Block8.t5,Block8.ok5⟩
  · exact ⟨Block8.t6,Block8.ok6⟩
  · exact ⟨Block8.t7,Block8.ok7⟩
  · exact ⟨Block8.t8,Block8.ok8⟩
  · exact ⟨Block8.t9,Block8.ok9⟩
  · exact ⟨Block8.t10,Block8.ok10⟩
  · exact ⟨Block8.t11,Block8.ok11⟩
  · exact ⟨Block8.t12,Block8.ok12⟩
  · exact ⟨Block8.t13,Block8.ok13⟩
  · exact ⟨Block8.t14,Block8.ok14⟩
  · exact ⟨Block8.t15,Block8.ok15⟩
  · exact ⟨Block8.t16,Block8.ok16⟩
  · exact ⟨Block8.t17,Block8.ok17⟩
  · exact ⟨Block8.t18,Block8.ok18⟩
  · exact ⟨Block8.t19,Block8.ok19⟩
#print axioms rect_link_8
end OSP.Borsuk.ThinCertificate
