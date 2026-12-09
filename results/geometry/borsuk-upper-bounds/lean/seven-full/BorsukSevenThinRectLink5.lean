import BorsukSevenThinRectSelect
import BorsukSevenThinBlocks5
namespace OSP.Borsuk.ThinCertificate
set_option maxRecDepth 4096
set_option maxHeartbeats 0
theorem rect_link_5 (h : Fin 4) (t : Fin 5) :
    ∃ tree : QPProof QPLeaf, tree.check (leafOK (rectAt 5 h t).gate) (rectAt 5 h t).box=true := by
  fin_cases h <;> fin_cases t
  · exact ⟨Block5.t0,Block5.ok0⟩
  · exact ⟨Block5.t1,Block5.ok1⟩
  · exact ⟨Block5.t2,Block5.ok2⟩
  · exact ⟨Block5.t3,Block5.ok3⟩
  · exact ⟨Block5.t4,Block5.ok4⟩
  · exact ⟨Block5.t5,Block5.ok5⟩
  · exact ⟨Block5.t6,Block5.ok6⟩
  · exact ⟨Block5.t7,Block5.ok7⟩
  · exact ⟨Block5.t8,Block5.ok8⟩
  · exact ⟨Block5.t9,Block5.ok9⟩
  · exact ⟨Block5.t10,Block5.ok10⟩
  · exact ⟨Block5.t11,Block5.ok11⟩
  · exact ⟨Block5.t12,Block5.ok12⟩
  · exact ⟨Block5.t13,Block5.ok13⟩
  · exact ⟨Block5.t14,Block5.ok14⟩
  · exact ⟨Block5.t15,Block5.ok15⟩
  · exact ⟨Block5.t16,Block5.ok16⟩
  · exact ⟨Block5.t17,Block5.ok17⟩
  · exact ⟨Block5.t18,Block5.ok18⟩
  · exact ⟨Block5.t19,Block5.ok19⟩
#print axioms rect_link_5
end OSP.Borsuk.ThinCertificate
